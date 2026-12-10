// ConvictionBenchUpgrades - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe
// retail 1.04 and the Ubisoft Connect 2015 build; addresses in comments are retail).
//
// Guns picked up in the field have no attachments; a weapon stash (the "mod bench") puts them on.
// In the retail game, every gun the player is given at once gets every attachment unlocked for its type
// in the P.E.C. profile. With this plugin:
//   - A gun picked up in the field (UPickUpState: pick up / swap with a gun on the floor or a body;
//     UAutoPickUpState: walk over it) stays bare (no scope, suppressor, laser, extended magazine, ...).
//   - Using a weapon stash puts the unlocked attachments on every gun you carry, and a gun you take
//     from the stash comes with them.
//   - Every other time the game gives you a gun you get your modded version, as in retail: the starting
//     loadout when a map loads, a respawn / checkpoint reload, and checkpoint jumps (anything that
//     goes through the game's own checkpoint load).
//   - A gun that has attachments keeps them if you drop it and pick it up again. A dropped gun can come
//     back with no attachment instances (retail hides this by applying the profile on every pickup),
//     so the guns carried with attachments this level are remembered with the slots they had, and
//     exactly those are put back (a guard's gun keeps the guard's set, not the profile's).
//
// How the game does it (Conviction_game.exe, image base 0x400000; thiscall, ecx = the weapon):
//   0x53ED77  ApplyProfileUpgrades(pawn, removeLocked): for each class in the weapon's supported
//             upgrade list (+0xD90/+0xD94), asks the profile whether it is locked; if not, and no
//             instance is attached yet, spawns and attaches it (0x53EC45). Instances: +0xDA0/+0xDA4.
//   0x53F53C  ABasicWeapon::GiveTo (vtable +0x4E4). For a player pawn (+0x64 bit 0x100000): reattach
//             the existing upgrade instances (0x53E9EC, returns 1 if there were any); if there were
//             none, call ApplyProfileUpgrades (call at 0x53F5A4)  <- hooked
//   Respawns and checkpoint loads (seen in v1's log) spawn a new player pawn and give it its loadout
//   through GiveTo; they do not go through the inventory serialize at 0x5A9CCA.
//   Player states (State +0x5C = the player pawn), slot +0xA4 begin, +0xAC end, all hooked. A gun is
//   a field pickup only while the pawn receiving it is in a pickup state (8 s of game time on states
//   that never end, 120 s for the stash); the new pawn of a respawn never is:
//     UUseWeaponStashState 0x10A8214  (0x763148 / 0x7627F9 "WEAPON_STASH_END")
//     UPickUpState         0x10A951C  (0x76788E / 0x767175; the give happens in an anim event between)
//     UAutoPickUpState     0x10A9164  (0x766400 gives the gun inside begin / 0x766244)
//   Pawn +0x11F4 = inventory (+0x2C owner pawn, +0x48/+0x4C the two guns).
// The P.E.C. stash display racks (0x779EB7) and buying an upgrade at the stash (0x77BD83) are not
// touched: they happen at the stash.
//
// Co-op / online: attachments change damage and accuracy, so in a networked session the plugin uses
// retail rules unless [Bench] Coop=1 (Conviction.Sync gives the guest the host's settings). Everything
// it decides on comes from the simulation: state begin / end calls and level time (LevelInfo
// TimeSeconds), never the PC clock, and the open-state table is emptied on a new level, so both PCs
// make the same choice. Its own INI watcher is off while networked.
//
// Every address is checked against its expected bytes first; on any mismatch nothing is patched.

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <share.h>
#include "scc.h"

using scc::g_log;
using scc::g_ini;
using scc::IsGameProcess;
using scc::OpenLog;
using scc::Log;
using scc::IniTime;
using scc::CheckBytes;

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses: scc::VA(retail 1.04, Ubisoft Connect 2015), 0 on any other build
// ---------------------------------------------------------------------------------------------
const DWORD FN_ApplyUpgrades = scc::VA(0x0053ED77, 0x0053F4A6);
const DWORD FN_SpawnUpgrade = scc::VA(0x0053EC45, 0x0053F374);   // thiscall(index), ret 4: spawn supported[index] and attach
const DWORD FN_GiveTo = scc::VA(0x0053F53C, 0x0053FC6B);
const DWORD CALL_GiveApply = scc::VA(0x0053F5A4, 0x0053FCD3);    // E8 -> ApplyProfileUpgrades, in GiveTo
constexpr DWORD SLOT_Begin = 0xA4;
constexpr DWORD SLOT_End = 0xAC;
const DWORD VT_BasicWeapon = scc::VA(0x00FAD7FC, 0x00FAD834);
constexpr DWORD SLOT_GiveTo = 0x4E4;
const DWORD G_NetSession = scc::VA(0x0142DFC4, 0x0142F084);      // != 0: networked lockstep session

constexpr DWORD W_Owner = 0x7C;
constexpr DWORD W_Supported = 0xD90;
constexpr DWORD W_SupportedCount = 0xD94;
constexpr DWORD W_Upgrades = 0xDA0;
constexpr DWORD W_UpgradeCount = 0xDA4;
constexpr DWORD A_Flags64 = 0x64;               // bit 0x100000: player pawn
constexpr DWORD P_Inventory = 0x11F4;
constexpr DWORD INV_Pawn = 0x2C;
constexpr DWORD INV_Weapons = 0x48;             // two weapon slots
constexpr DWORD ST_Pawn = 0x5C;
constexpr DWORD A_Level = 0x130;                // actor -> LevelInfo
constexpr DWORD LI_TimeSeconds = 0x688;         // float, level time (the same on both co-op PCs)
const DWORD FN_LevelInfo = scc::VA(0x00592735, 0x00592CA9);      // cdecl: engine level's actor 0 (LevelInfo) or null
constexpr DWORD LI_GameInfo = 0x7FC;
constexpr DWORD GI_Players = 0x3C0;             // TArray<PlayerController*>: data, count
constexpr DWORD PC_Pawn = 0x388;

// A state that never ended (map unloaded or checkpoint loaded mid-pickup) stops counting after this
// much level time.
constexpr float kPickupTimeout = 8.0f;
constexpr float kStashTimeout = 120.0f;

// Expected bytes at each address. ubi / ubiHex: the Ubisoft Connect address, and its bytes where they
// differ from retail (null = the same bytes).
struct Sig {
    DWORD va, ubi;
    const char* hex;
    const char* ubiHex;
    const char* what;
};
const Sig kSigs[] = {
    {0x0053ED77, 0x0053F4A6, "55 8B EC 51 51 53 56 8B F1 8B 4D 08 E8", nullptr, "ApplyProfileUpgrades"},
    {0x0053EC45, 0x0053F374, "55 8B EC 8B 45 08 83 EC 0C 53 8B D9 8B 8B 94 0D", nullptr, "spawn upgrade at index"},
    // GiveTo: if (!ReattachUpgrades()) ApplyProfileUpgrades(owner, 0)
    {0x0053F593, 0x0053FCC2, "8B CE E8 52 F4 FF FF 85 C0 75 0B 50 FF 76 7C 8B CE E8 CE F7 FF FF", nullptr,
     "GiveTo apply call"},
    {0x00763148, 0x00763495, "55 8D 6C 24 88 81 EC D4 00 00 00", nullptr, "stash state begin"},
    {0x007627F9, 0x00762B41, "56 8B F1 FF B6 20 01 00 00 8B 06 FF 90 1C 01 00 00", nullptr, "stash state end"},
    {0x0076788E, 0x00767BD6, "56 8B F1 8B 46 5C 81 A0 3C 0A 00 00", nullptr, "pickup state begin"},
    {0x00767175, 0x007674BD, "56 8B F1 8B 06 6A 01 FF 90 38 01 00", nullptr, "pickup state end"},
    {0x00766400, 0x0076674D, "55 8B EC 83 EC 0C 53 56 8B F1 8B 06", nullptr, "auto pickup state begin"},
    {0x00766244, 0x00766591, "56 8B F1 8B 06 6A 01 FF 90 38 01 00", nullptr, "auto pickup state end"},
    {0x00592735, 0x00592CA9, "E8 29 05 20 00 85 C0 74 0C 8B 10 8B C8 FF 92 04 01 00 00",
     "E8 1E 02 20 00 85 C0 74 0C 8B 10 8B C8 FF 92 04 01 00 00", "GetLevelInfo"},
};

// The running build's address and bytes of a signature.
DWORD SigVA(const Sig& s) { return scc::VA(s.va, s.ubi); }
const char* SigHex(const Sig& s) {
    return scc::UbiLayout() && s.ubiHex ? s.ubiHex : s.hex;
}

// ---------------------------------------------------------------------------------------------
// Config / log
// ---------------------------------------------------------------------------------------------
struct Config {
    bool enabled = true;
    bool applyOnOpen = true;
    bool coop = false;
    bool log = true;
};
Config g_cfg;
char g_dir[MAX_PATH];
FILETIME g_iniTime = {};
DWORD g_lastIniCheck = 0;

void LoadConfig() {
    g_cfg.enabled = GetPrivateProfileIntA("Bench", "Enabled", 1, g_ini) != 0;
    g_cfg.applyOnOpen = GetPrivateProfileIntA("Bench", "UpgradeCarriedGuns", 1, g_ini) != 0;
    g_cfg.coop = GetPrivateProfileIntA("Bench", "Coop", 0, g_ini) != 0;
    g_cfg.log = GetPrivateProfileIntA("Bench", "Log", 1, g_ini) != 0;
}

bool Networked();

void MaybeReloadConfig() {
    // In a networked session only Conviction.Sync may change settings (both PCs at the same time).
    if (Networked()) return;
    DWORD now = GetTickCount();
    if (now - g_lastIniCheck < 1000) return;
    g_lastIniCheck = now;
    FILETIME t;
    if (!IniTime(&t) || CompareFileTime(&t, &g_iniTime) == 0) return;
    g_iniTime = t;
    LoadConfig();
    Log("INI reloaded: Enabled=%d UpgradeCarriedGuns=%d Coop=%d", g_cfg.enabled, g_cfg.applyOnOpen, g_cfg.coop);
}

inline int& I32(BYTE* p, DWORD off) { return *reinterpret_cast<int*>(p + off); }
inline DWORD& U32(BYTE* p, DWORD off) { return *reinterpret_cast<DWORD*>(p + off); }
inline BYTE* PTR(BYTE* p, DWORD off) { return reinterpret_cast<BYTE*>(U32(p, off)); }

// Class name of a polymorphic object from its MSVC RTTI, or "?".
const char* ClassName(BYTE* obj) {
    __try {
        if (!obj) return "null";
        DWORD vt = U32(obj, 0);
        if (vt < 0x00F00000 || vt >= 0x01400000) return "?";
        BYTE* col = reinterpret_cast<BYTE*>(*reinterpret_cast<DWORD*>(vt - 4));
        DWORD c = reinterpret_cast<DWORD>(col);
        if (c < 0x00F00000 || c >= 0x01400000) return "?";
        BYTE* td = PTR(col, 0xC);
        DWORD t = reinterpret_cast<DWORD>(td);
        if (t < 0x00F00000 || t >= 0x01600000) return "?";
        const char* n = reinterpret_cast<const char*>(td + 8);
        if (n[0] != '.' || n[1] != '?' || n[2] != 'A') return "?";
        return n + 4;  // skip ".?AV"
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return "?";
    }
}

bool Networked() {
    __try {
        return *reinterpret_cast<volatile DWORD*>(G_NetSession) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// Mod rules in force right now.
bool Active() {
    MaybeReloadConfig();
    if (!g_cfg.enabled) return false;
    if (Networked() && !g_cfg.coop) return false;
    return true;
}

bool IsWeapon(BYTE* w) {
    __try {
        if (!w) return false;
        DWORD vt = U32(w, 0);
        if (vt < 0x00F00000 || vt >= 0x01400000) return false;
        return reinterpret_cast<DWORD*>(vt)[SLOT_GiveTo / 4] == FN_GiveTo;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

bool IsPlayerPawn(BYTE* p) {
    __try {
        return p && (U32(p, A_Flags64) & 0x100000) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

int AttachedCount(BYTE* w) {
    __try {
        int n = I32(w, W_UpgradeCount);
        if (n <= 0 || n > 64) return 0;
        DWORD* arr = reinterpret_cast<DWORD*>(PTR(w, W_Upgrades));
        if (!arr) return 0;
        int c = 0;
        for (int i = 0; i < n; ++i)
            if (arr[i]) ++c;
        return c;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return 0;
    }
}

// Bit i set: slot i (supported index i) holds an instance. 0 if the lists don't line up.
DWORD AttachedMask(BYTE* w) {
    __try {
        int n = I32(w, W_UpgradeCount);
        DWORD* arr = reinterpret_cast<DWORD*>(PTR(w, W_Upgrades));
        if (n <= 0 || n > 32 || !arr || I32(w, W_SupportedCount) != n) return 0;
        DWORD m = 0;
        for (int i = 0; i < n; ++i)
            if (arr[i]) m |= 1u << i;
        return m;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return 0;
    }
}

using ApplyFn = void(__fastcall*)(BYTE* w, void*, BYTE* pawn, int removeLocked);
using SpawnUpgradeFn = int(__fastcall*)(BYTE* w, void*, int index);
const SpawnUpgradeFn SpawnUpgrade = reinterpret_cast<SpawnUpgradeFn>(FN_SpawnUpgrade);
using StateFn = void(__fastcall*)(BYTE* state, void*);
const ApplyFn ApplyUpgrades = reinterpret_cast<ApplyFn>(FN_ApplyUpgrades);

// ---------------------------------------------------------------------------------------------
// Player state tracking
// ---------------------------------------------------------------------------------------------
enum Kind { kStash, kPickup, kAutoPickup, kKinds };
const char* const kKindName[kKinds] = {"stash", "pickup", "auto pickup"};

struct StateHook {
    DWORD vtable, begin, end;
};
const StateHook kStates[kKinds] = {
    {scc::VA(0x010A8214, 0x010A826C), scc::VA(0x00763148, 0x00763495), scc::VA(0x007627F9, 0x00762B41)},  // UUseWeaponStashState
    {scc::VA(0x010A951C, 0x010A9574), scc::VA(0x0076788E, 0x00767BD6), scc::VA(0x00767175, 0x007674BD)},  // UPickUpState
    {scc::VA(0x010A9164, 0x010A91BC), scc::VA(0x00766400, 0x0076674D), scc::VA(0x00766244, 0x00766591)},  // UAutoPickUpState
};

// States between begin and end. A state object is reused, so it is keyed by pointer.
struct Open {
    BYTE* state;
    BYTE* pawn;   // state +0x5C; a respawn makes a new pawn, so its loadout never matches
    BYTE* level;  // the pawn's LevelInfo when the state began
    int kind;
    float since;  // level time when the state began
};
constexpr int kMaxOpen = 8;
Open g_open[kMaxOpen] = {};
BYTE* g_inCall[kKinds] = {};  // pawn of the begin / end call of this kind running now
scc::LevelWatch g_level;      // map load, LevelInfo change or checkpoint load empties the tables

// Guns the player has carried with attachments this level. Dropping a gun can leave it without its
// attachment instances; retail then re-applies the profile on pickup. The plugin puts back the slots
// the gun had instead, so a gun taken from a guard keeps the guard's attachments.
struct Kept {
    BYTE* gun;
    DWORD vtable;  // a freed gun's address reused by another class doesn't match
    DWORD mask;    // AttachedMask when last seen with attachments
};
constexpr int kMaxKept = 32;
Kept g_kept[kMaxKept] = {};
int g_keptNext = 0;

// The pawn's LevelInfo and the level time. False if the pawn can't be read.
bool PawnTime(BYTE* pawn, BYTE** level, float* now) {
    __try {
        BYTE* li = pawn ? PTR(pawn, A_Level) : nullptr;
        if (!li) return false;
        *level = li;
        *now = *reinterpret_cast<float*>(li + LI_TimeSeconds);
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// A new level or a checkpoint load: every entry belongs to pawns, guns and states that are gone (their
// addresses may be reused, and a new map's LevelInfo can land at the old address).
void ForgetOldLevel(BYTE* level, float now) {
    if (!g_level.Changed(level, now)) return;
    memset(g_open, 0, sizeof(g_open));
    memset(g_kept, 0, sizeof(g_kept));
    g_keptNext = 0;
}

DWORD VTable(BYTE* w) {
    __try {
        return w ? U32(w, 0) : 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return 0;
    }
}

// The entry of a gun carried with attachments this level, or null.
Kept* FindKept(BYTE* w, BYTE* pawn) {
    BYTE* level = nullptr;
    float now = 0.0f;
    if (!w || !PawnTime(pawn, &level, &now)) return nullptr;
    ForgetOldLevel(level, now);
    DWORD vt = VTable(w);
    for (Kept& k : g_kept)
        if (k.gun == w && k.vtable == vt) return &k;
    return nullptr;
}

// Remember the gun's attachments (refreshed each time it is seen with some).
void Keep(BYTE* w, BYTE* pawn) {
    if (!w || AttachedCount(w) == 0) return;
    DWORD mask = AttachedMask(w);
    if (Kept* k = FindKept(w, pawn)) {
        if (mask) k->mask = mask;
        return;
    }
    BYTE* level = nullptr;
    float now = 0.0f;
    if (!PawnTime(pawn, &level, &now)) return;
    g_kept[g_keptNext] = {w, VTable(w), mask};
    g_keptNext = (g_keptNext + 1) % kMaxKept;
}

// Put back the slots in mask that are empty. Returns how many were attached.
int Restore(BYTE* w, DWORD mask) {
    int got = 0;
    __try {
        // 0x53EC45 indexes the slots by supported index unchecked: only when both lists line up.
        int n = I32(w, W_SupportedCount);
        DWORD* slots = reinterpret_cast<DWORD*>(PTR(w, W_Upgrades));
        if (n <= 0 || n > 32 || !PTR(w, W_Supported) || !slots || I32(w, W_UpgradeCount) != n) return 0;
        for (int i = 0; i < n; ++i)
            if ((mask & (1u << i)) && !slots[i] && SpawnUpgrade(w, nullptr, i) && slots[i]) ++got;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        Log("exception while restoring attachments on %p", w);
    }
    return got;
}

// Remember the carried guns that have attachments (before a pickup may drop one).
void KeepCarried(BYTE* pawn) {
    __try {
        if (!IsPlayerPawn(pawn)) return;
        BYTE* inv = PTR(pawn, P_Inventory);
        if (!inv || PTR(inv, INV_Pawn) != pawn) return;
        for (int i = 0; i < 2; ++i) {
            BYTE* w = PTR(inv, INV_Weapons + 4 * i);
            if (IsWeapon(w) && PTR(w, W_Owner) == pawn) Keep(w, pawn);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
}

// An entry that no longer counts: another level, timed out, or level time went back (checkpoint load).
bool Expired(const Open& o, BYTE* level, float now) {
    if (!o.state || o.level != level) return true;
    float age = now - o.since;
    return age < 0.0f || age >= (o.kind == kStash ? kStashTimeout : kPickupTimeout);
}

void MarkOpen(BYTE* state, int kind) {
    BYTE* pawn = nullptr;
    __try {
        pawn = PTR(state, ST_Pawn);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    BYTE* level = nullptr;
    float now = 0.0f;
    if (!PawnTime(pawn, &level, &now)) return;  // no level: InState can't match it anyway
    ForgetOldLevel(level, now);
    Open* slot = nullptr;
    for (Open& o : g_open)
        if (o.state == state) slot = &o;
    for (Open& o : g_open)
        if (!slot && Expired(o, level, now)) slot = &o;
    if (!slot) {  // all in use: replace the one that began first
        slot = &g_open[0];
        for (Open& o : g_open)
            if (o.since < slot->since) slot = &o;
    }
    *slot = {state, pawn, level, kind, now};
}

void MarkClosed(BYTE* state) {
    for (Open& o : g_open)
        if (o.state == state) o = Open();
}

// Is this pawn in a state of this kind (begin..end)?
bool InState(int kind, BYTE* pawn) {
    if (g_inCall[kind] && g_inCall[kind] == pawn) return true;
    BYTE* level = nullptr;
    float now = 0.0f;
    if (!PawnTime(pawn, &level, &now)) return false;
    ForgetOldLevel(level, now);
    for (const Open& o : g_open)
        if (o.kind == kind && o.pawn == pawn && !Expired(o, level, now)) return true;
    return false;
}

// Put the unlocked attachments on the guns the player carries.
void UpgradeCarried(BYTE* pawn, const char* why) {
    __try {
        if (!IsPlayerPawn(pawn)) {
            Log("%s: state pawn %p (%s) is not a player pawn, skipped", why, pawn, ClassName(pawn));
            return;
        }
        BYTE* inv = PTR(pawn, P_Inventory);
        if (!inv || PTR(inv, INV_Pawn) != pawn) {
            Log("%s: no inventory on pawn %p", why, pawn);
            return;
        }
        for (int i = 0; i < 2; ++i) {
            BYTE* w = PTR(inv, INV_Weapons + 4 * i);
            if (!IsWeapon(w) || PTR(w, W_Owner) != pawn) continue;
            int before = AttachedCount(w);
            ApplyUpgrades(w, nullptr, pawn, 0);
            int after = AttachedCount(w);
            Keep(w, pawn);
            if (g_cfg.log) Log("%s: slot %d %s %p attachments %d -> %d", why, i, ClassName(w), w, before, after);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        Log("%s: exception while upgrading carried guns", why);
    }
}

// Turning the mod off offline: the guns carried now get what retail would have given them (field
// pickups were left bare). Game thread, from ConvictionReload only (never inside a give).
void UpgradeAllPlayers(const char* why) {
    BYTE* pawns[8];
    int n = 0;
    __try {
        BYTE* li = reinterpret_cast<BYTE*(__cdecl*)()>(FN_LevelInfo)();
        BYTE* gi = li ? PTR(li, LI_GameInfo) : nullptr;
        BYTE** pcs = gi ? reinterpret_cast<BYTE**>(PTR(gi, GI_Players)) : nullptr;
        int count = gi ? I32(gi, GI_Players + 4) : 0;
        for (int i = 0; pcs && i < count && i < 8; ++i) {
            BYTE* pawn = pcs[i] ? PTR(pcs[i], PC_Pawn) : nullptr;
            if (IsPlayerPawn(pawn)) pawns[n++] = pawn;
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return;
    }
    for (int i = 0; i < n; ++i) UpgradeCarried(pawns[i], why);
}

void StateBegin(int kind, BYTE* state) {
    MarkOpen(state, kind);
    if (kind != kStash) KeepCarried(PTR(state, ST_Pawn));
    BYTE* outer = g_inCall[kind];
    g_inCall[kind] = PTR(state, ST_Pawn);
    reinterpret_cast<StateFn>(kStates[kind].begin)(state, nullptr);
    g_inCall[kind] = outer;
    if (kind == kStash && Active()) {
        if (g_cfg.log) Log("weapon stash opened");
        if (g_cfg.applyOnOpen) UpgradeCarried(PTR(state, ST_Pawn), "stash open");
    }
}

void StateEnd(int kind, BYTE* state) {
    BYTE* outer = g_inCall[kind];
    g_inCall[kind] = PTR(state, ST_Pawn);
    reinterpret_cast<StateFn>(kStates[kind].end)(state, nullptr);
    g_inCall[kind] = outer;
    MarkClosed(state);
    if (kind == kStash && Active()) {
        if (g_cfg.applyOnOpen) UpgradeCarried(PTR(state, ST_Pawn), "stash closed");
        if (g_cfg.log) Log("weapon stash closed");
    }
}

void __fastcall Hook_StashBegin(BYTE* s, void*) { StateBegin(kStash, s); }
void __fastcall Hook_StashEnd(BYTE* s, void*) { StateEnd(kStash, s); }
void __fastcall Hook_PickupBegin(BYTE* s, void*) { StateBegin(kPickup, s); }
void __fastcall Hook_PickupEnd(BYTE* s, void*) { StateEnd(kPickup, s); }
void __fastcall Hook_AutoBegin(BYTE* s, void*) { StateBegin(kAutoPickup, s); }
void __fastcall Hook_AutoEnd(BYTE* s, void*) { StateEnd(kAutoPickup, s); }
void* const kBeginHooks[kKinds] = {&Hook_StashBegin, &Hook_PickupBegin, &Hook_AutoBegin};
void* const kEndHooks[kKinds] = {&Hook_StashEnd, &Hook_PickupEnd, &Hook_AutoEnd};

// ---------------------------------------------------------------------------------------------
// Hooks
// ---------------------------------------------------------------------------------------------
// GiveTo -> ApplyProfileUpgrades (only reached when the gun has no attachments yet).
void __fastcall Hook_GiveApply(BYTE* w, void*, BYTE* pawn, int removeLocked) {
    bool atStash = InState(kStash, pawn);
    bool field = Active() && !atStash && (InState(kPickup, pawn) || InState(kAutoPickup, pawn));
    Kept* k = field ? FindKept(w, pawn) : nullptr;
    bool kept = k != nullptr;
    if (field && !kept) {
        if (g_cfg.log) Log("field pickup: %s %p stays bare", ClassName(w), w);
        return;
    }
    if (!kept || !k->mask || Restore(w, k->mask) == 0) ApplyUpgrades(w, nullptr, pawn, removeLocked);
    Keep(w, pawn);
    if (g_cfg.log && g_cfg.enabled)
        Log("%s: %s %p gets %d attachment(s)",
            kept ? "picked up again" : atStash ? "taken at stash" : "given (spawn / load)", ClassName(w), w,
            AttachedCount(w));
}

// ---------------------------------------------------------------------------------------------
// Install
// ---------------------------------------------------------------------------------------------
bool Patch(DWORD at, const void* bytes, SIZE_T n) {
    DWORD old;
    if (!VirtualProtect(reinterpret_cast<void*>(at), n, PAGE_EXECUTE_READWRITE, &old)) return false;
    memcpy(reinterpret_cast<void*>(at), bytes, n);
    VirtualProtect(reinterpret_cast<void*>(at), n, old, &old);
    FlushInstructionCache(GetCurrentProcess(), reinterpret_cast<void*>(at), n);
    return true;
}

bool RedirectCall(DWORD at, DWORD expectTarget, void* to) {
    if (*reinterpret_cast<BYTE*>(at) != 0xE8) return false;
    DWORD target = at + 5 + *reinterpret_cast<DWORD*>(at + 1);
    if (target != expectTarget) return false;
    BYTE code[5] = {0xE8};
    *reinterpret_cast<DWORD*>(code + 1) = reinterpret_cast<DWORD>(to) - (at + 5);
    return Patch(at, code, 5);
}

bool g_installed = false;
bool g_rulesOn = false;  // Enabled as of the last load / ConvictionReload (the INI watcher may change g_cfg first)

bool Install() {
    if (scc::GameBuild() == scc::BUILD_UNKNOWN) {
        Log("Conviction_game.exe build not known (neither retail 1.04 nor Ubisoft Connect 2015)");
        return false;
    }
    bool ok = true;
    for (const Sig& s : kSigs)
        if (!CheckBytes(SigVA(s), SigHex(s))) {
            Log("Signature mismatch at %08lX (%s)", SigVA(s), s.what);
            ok = false;
        }
    for (int k = 0; k < kKinds; ++k) {
        if (!kStates[k].vtable || !kStates[k].begin || !kStates[k].end) {
            Log("%s state addresses are not mapped on this build; not installed", kKindName[k]);
            ok = false;
            continue;
        }
        const DWORD* vt = reinterpret_cast<const DWORD*>(kStates[k].vtable);
        if (vt[SLOT_Begin / 4] != kStates[k].begin || vt[SLOT_End / 4] != kStates[k].end) {
            Log("%s state vtable %08lX does not match (+0xA4 %08lX, +0xAC %08lX)", kKindName[k], kStates[k].vtable,
                vt[SLOT_Begin / 4], vt[SLOT_End / 4]);
            ok = false;
        }
    }
    if (reinterpret_cast<const DWORD*>(VT_BasicWeapon)[SLOT_GiveTo / 4] != FN_GiveTo) {
        Log("ABasicWeapon vtable +0x4E4 does not match");
        ok = false;
    }
    if (!ok) return false;
    if (!RedirectCall(CALL_GiveApply, FN_ApplyUpgrades, reinterpret_cast<void*>(&Hook_GiveApply))) return false;
    for (int k = 0; k < kKinds; ++k) {
        DWORD b = reinterpret_cast<DWORD>(kBeginHooks[k]), e = reinterpret_cast<DWORD>(kEndHooks[k]);
        if (!Patch(kStates[k].vtable + SLOT_Begin, &b, 4) || !Patch(kStates[k].vtable + SLOT_End, &e, 4)) return false;
    }
    return true;
}

}  // namespace

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(module);

    if (!IsGameProcess()) return TRUE;

    GetModuleFileNameA(module, g_dir, MAX_PATH);
    if (char* slash = strrchr(g_dir, '\\')) *slash = '\0';
    snprintf(g_ini, sizeof(g_ini), "%s\\ConvictionBenchUpgrades.ini", g_dir);
    LoadConfig();
    IniTime(&g_iniTime);
    if (g_cfg.log) {
        g_log = OpenLog(g_dir, "ConvictionBenchUpgrades");
    }
    Log("ConvictionBenchUpgrades 4 loaded: Enabled=%d UpgradeCarriedGuns=%d Coop=%d (game build: %s)", g_cfg.enabled,
        g_cfg.applyOnOpen, g_cfg.coop, scc::BuildName(scc::GameBuild()));
    if (!Install()) {
        Log("Unsupported game build; nothing was changed");
        return TRUE;
    }
    g_installed = true;
    g_rulesOn = g_cfg.enabled;
    if (!scc::InstallLevelGen()) Log("Map load counter not hooked; tables reset on LevelInfo or level time only");
    Log("Hooks installed (give %08lX, stash / pickup / auto pickup states)", CALL_GiveApply);
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// Every setting is read at use time. Enabled 1 -> 0 offline also upgrades the carried guns.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_ini[0]) return 1;  // not loaded into the game
    LoadConfig();
    IniTime(&g_iniTime);
    Log("Settings reloaded (Conviction.Sync): Enabled=%d UpgradeCarriedGuns=%d Coop=%d", g_cfg.enabled,
        g_cfg.applyOnOpen, g_cfg.coop);
    if (g_installed && g_rulesOn && !g_cfg.enabled && !Networked()) UpgradeAllPlayers("mod turned off");
    g_rulesOn = g_cfg.enabled;
    return 1;
}
