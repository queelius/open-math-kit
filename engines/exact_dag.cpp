// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Alexander Richard Towell
// Certificate generator matching the LowerBin subcube-DAG Lean 4 verifier
// (adapted from Seonglae Cho / seonglae, open-goat/pequalnp-proofs PR #92490).

// Fast bottom-up subcube LowerBin DAG prover for pequalnp V_meta exact circuit size units.
// Produces exact JSON certificates matching the LowerBin / lowerDagF Lean 4 verifier.
// Supports n <= 7 (up to 128-bit truth tables using unsigned __int128).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using U128 = unsigned __int128;

static std::string u128_to_hex(U128 v) {
    if (v == 0) return "0";
    static const char* hex = "0123456789abcdef";
    std::string s;
    while (v > 0) {
        s.push_back(hex[v & 15]);
        v >>= 4;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static U128 hex_to_u128(const std::string& s) {
    U128 v = 0;
    size_t i = 0;
    if (s.size() >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) i = 2;
    for (; i < s.size(); ++i) {
        char c = s[i];
        int d = 0;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (c >= 'a' && c <= 'f') d = 10 + (c - 'a');
        else if (c >= 'A' && c <= 'F') d = 10 + (c - 'A');
        else continue;
        v = (v << 4) | (U128)d;
    }
    return v;
}

static U128 dec_to_u128(const std::string& s) {
    U128 v = 0;
    for (char c : s) {
        if (c >= '0' && c <= '9') v = v * 10 + (U128)(c - '0');
    }
    return v;
}

static inline U128 canon(U128 mask, U128 w) {
    U128 v = w & mask;
    if (v == 0 || v == mask) return 0;
    U128 iv = mask ^ v;
    return v < iv ? v : iv;
}

static inline U128 binOp(U128 mask, int op, U128 a, U128 b) {
    if (op == 0) return canon(mask, a & b);
    if (op == 1) return canon(mask, a | b);
    if (op == 2) return canon(mask, a & (mask ^ b));
    return canon(mask, (mask ^ a) & b);
}

static bool dagPart(const U128* ws, int len, U128 p, U128 n) {
    if (p == 0 || n == 0) return true;
    if (len == 0) return false;
    U128 w = ws[0];
    U128 up = p & w;
    U128 dn = n & w;
    if (!dagPart(ws + 1, len - 1, up, dn)) return false;
    return dagPart(ws + 1, len - 1, p ^ up, n ^ dn);
}

struct HistStep {
    U128 w, a, b;
};

struct Bound {
    int sub_id;
    U128 cut;
    std::vector<U128> stock;
    int lower;
    U128 goal;
};

static inline bool contains_u128(const std::vector<U128>& v, U128 x) {
    for (U128 e : v) if (e == x) return true;
    return false;
}

static inline bool availB(const std::vector<U128>& bank, U128 w) {
    return w == 0 || contains_u128(bank, w);
}

static bool recipeGateBin(U128 cut, const std::vector<U128>& bank, U128 vc, U128 ac, U128 bc) {
    if (!availB(bank, ac) || !availB(bank, bc)) return false;
    for (int op = 0; op < 4; ++op) {
        if (vc == binOp(cut, op, ac, bc)) return true;
    }
    return false;
}

// Exact mirror of Lean's boundCloses (V_meta_94657__k11.lean lines 904-920).
// hist is stored oldest-first in C++ (hist.back() is newest, i.e., head of Lean's hist list).
static bool boundCloses(U128 target, int fuel, const std::vector<U128>& ws,
                        const std::vector<HistStep>& hist, const Bound& b) {
    if (canon(b.cut, target) != b.goal || b.goal == 0) return false;
    int fc = 0;
    for (U128 w : ws) {
        U128 v = w & b.cut;
        if (v == 0 || v == b.cut) ++fc;
    }
    int rem = fuel > fc ? (fuel - fc) : 0;
    if (!(rem < b.lower)) return false;

    // recipeStart: foldr over ws (in Lean, List.rec processes tail first, then prepends head)
    std::vector<U128> start;
    start.reserve(ws.size());
    for (int i = (int)ws.size() - 1; i >= 0; --i) {
        U128 v = canon(b.cut, ws[i]);
        if (!availB(b.stock, v) && !contains_u128(start, v)) {
            start.push_back(v);
        }
    }
    if (!((int)start.size() + rem < b.lower)) return false;

    // recipeClose: foldl over Lean's hist (newest-first, i.e., C++ hist back-to-front)
    std::vector<U128> needed = start;
    for (int i = (int)hist.size() - 1; i >= 0; --i) {
        U128 v = canon(b.cut, hist[i].w);
        if (contains_u128(needed, v)) {
            U128 va = canon(b.cut, hist[i].a);
            if (!availB(b.stock, va) && !contains_u128(needed, va)) needed.push_back(va);
            U128 vb = canon(b.cut, hist[i].b);
            if (!availB(b.stock, vb) && !contains_u128(needed, vb)) needed.push_back(vb);
        }
    }
    if (!((int)needed.size() + rem < b.lower)) return false;

    // replayRec: foldl over Lean's hist.reverse (oldest-first, i.e., C++ hist front-to-back)
    std::vector<U128> bank = b.stock;
    int replay_len = 0;
    for (size_t i = 0; i < hist.size(); ++i) {
        U128 v = canon(b.cut, hist[i].w);
        if (contains_u128(needed, v) && !availB(bank, v)) {
            U128 va = canon(b.cut, hist[i].a);
            U128 vb = canon(b.cut, hist[i].b);
            if (recipeGateBin(b.cut, bank, v, va, vb)) {
                bank.push_back(v);
                ++replay_len;
            }
        }
    }
    if (!(replay_len + rem < b.lower)) return false;
    for (U128 w : ws) {
        if (!availB(bank, canon(b.cut, w))) return false;
    }
    return true;
}

struct StateKey {
    int rem;
    std::vector<U128> ws;
    bool operator==(const StateKey& o) const {
        return rem == o.rem && ws == o.ws;
    }
};

struct StateKeyHash {
    size_t operator()(const StateKey& k) const noexcept {
        uint64_t h = (uint64_t)k.rem * 0x9e3779b97f4a7c15ULL;
        for (U128 w : k.ws) {
            uint64_t lo = (uint64_t)w;
            uint64_t hi = (uint64_t)(w >> 64);
            h ^= lo + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= hi + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

struct DagNode {
    int parent; // 0 = root, otherwise (parent_node_idx + 1)
    int token;
    int rem;
    std::vector<U128> ws;
    std::vector<HistStep> hist; // oldest-first
};

struct DagProof {
    enum Status { PROVED, FOUND_CIRCUIT, LIMIT } status = LIMIT;
    int fuel = 0;
    std::vector<int> used_bound_indices; // indices into subcubes
    std::vector<std::pair<int, int>> forest; // (parent, token) per node
    std::vector<std::vector<std::pair<int, int>>> links; // links[parent] = sorted (token, dest)
    std::vector<HistStep> circuit_hist; // if FOUND_CIRCUIT
};

static inline std::vector<U128> make_child_ws(const std::vector<U128>& ws, int a, int b, U128 z, bool keepA, bool keepB) {
    std::vector<U128> res;
    res.reserve(ws.size() + 1);
    bool inserted = false;
    for (int i = 0; i < (int)ws.size(); ++i) {
        if ((i == a && !keepA) || (i == b && !keepB)) continue;
        U128 w = ws[i];
        if (!inserted && z <= w) {
            res.push_back(z);
            inserted = true;
        }
        res.push_back(w);
    }
    if (!inserted) res.push_back(z);
    return res;
}

static DagProof run_dag(U128 mask, const std::vector<U128>& stock, U128 goal, int fuel,
                        const std::vector<Bound>& bds, int node_limit) {
    DagProof out;
    out.fuel = fuel;
    std::vector<DagNode> nodes;
    std::unordered_map<StateKey, int, StateKeyHash> seen;
    std::vector<std::vector<std::pair<int, int>>> links;
    links.emplace_back(); // parent = 0 (roots)
    std::vector<int> bound_hits(bds.size(), 0);

    auto check_local = [&](int rem, const std::vector<U128>& ws, const std::vector<HistStep>& hist) -> bool {
        if ((int)ws.size() > rem + 1) return true;
        if (!dagPart(ws.data(), (int)ws.size(), goal, mask ^ goal)) return true;
        for (size_t bi = 0; bi < bds.size(); ++bi) {
            if (boundCloses(goal, rem, ws, hist, bds[bi])) {
                bound_hits[bi]++;
                return true;
            }
        }
        return false;
    };

    int n_stock = (int)stock.size();
    int total_roots = 1 << n_stock;
    for (int tok = 0; tok < total_roots; ++tok) {
        std::vector<U128> ws;
        for (int j = 0; j < n_stock; ++j) {
            if ((tok >> j) & 1) ws.push_back(stock[j]);
        }
        std::sort(ws.begin(), ws.end());
        std::vector<HistStep> empty_hist;
        if (check_local(fuel, ws, empty_hist)) continue;
        if (contains_u128(ws, goal)) {
            out.status = DagProof::FOUND_CIRCUIT;
            return out;
        }
        StateKey key{fuel, ws};
        auto it = seen.find(key);
        int dest;
        if (it != seen.end()) {
            dest = it->second;
        } else {
            dest = (int)nodes.size();
            if (dest >= node_limit) {
                out.status = DagProof::LIMIT;
                return out;
            }
            seen.emplace(std::move(key), dest);
            nodes.push_back(DagNode{0, tok, fuel, std::move(ws), {}});
            links.emplace_back();
        }
        links[0].push_back({tok, dest});
    }

    for (size_t i = 0; i < nodes.size(); ++i) {
        int rem = nodes[i].rem;
        std::vector<U128> ws = nodes[i].ws;
        if (contains_u128(ws, goal)) {
            out.status = DagProof::FOUND_CIRCUIT;
            out.circuit_hist = nodes[i].hist;
            return out;
        }
        if (rem == 0) {
            // Should be impossible since dagPart passed with len <= 1 implies ws == {goal}
            out.status = DagProof::FOUND_CIRCUIT;
            out.circuit_hist = nodes[i].hist;
            return out;
        }
        int sz = (int)ws.size();
        if (sz >= 17) {
            out.status = DagProof::LIMIT;
            return out;
        }
        std::vector<HistStep> base_hist = nodes[i].hist;
        for (int a = 0; a < sz; ++a) {
            U128 x = ws[a];
            for (int b = a + 1; b < sz; ++b) {
                U128 y = ws[b];
                for (int op = 0; op < 4; ++op) {
                    U128 z = binOp(mask, op, x, y);
                    if (z == 0 || contains_u128(ws, z)) continue;
                    for (int keep = 0; keep < 4; ++keep) {
                        bool keepA = (keep & 1) != 0;
                        bool keepB = ((keep >> 1) & 1) != 0;
                        int newLen = sz - 1 + (keepA ? 1 : 0) + (keepB ? 1 : 0);
                        if (newLen > rem) continue;
                        std::vector<U128> ws2 = make_child_ws(ws, a, b, z, keepA, keepB);
                        std::vector<HistStep> hist2 = base_hist;
                        hist2.push_back(HistStep{z, x, y});
                        int tok = ((a * 16 + b) * 4 + op) * 4 + keep;
                        if (check_local(rem - 1, ws2, hist2)) continue;
                        if (contains_u128(ws2, goal)) {
                            out.status = DagProof::FOUND_CIRCUIT;
                            out.circuit_hist = std::move(hist2);
                            return out;
                        }
                        StateKey key{rem - 1, ws2};
                        auto it = seen.find(key);
                        int dest;
                        if (it != seen.end()) {
                            dest = it->second;
                        } else {
                            dest = (int)nodes.size();
                            if (dest >= node_limit) {
                                out.status = DagProof::LIMIT;
                                return out;
                            }
                            seen.emplace(std::move(key), dest);
                            nodes.push_back(DagNode{(int)i + 1, tok, rem - 1, std::move(ws2), std::move(hist2)});
                            links.emplace_back();
                        }
                        links[i + 1].push_back({tok, dest});
                    }
                }
            }
        }
    }

    out.status = DagProof::PROVED;
    out.forest.reserve(nodes.size());
    for (const auto& nd : nodes) out.forest.push_back({nd.parent, nd.token});
    for (auto& l : links) std::sort(l.begin(), l.end());
    out.links = std::move(links);
    std::vector<std::pair<int, int>> hit_bds;
    for (size_t bi = 0; bi < bds.size(); ++bi) {
        if (bound_hits[bi] > 0) hit_bds.push_back({-bound_hits[bi], bds[bi].sub_id});
    }
    std::sort(hit_bds.begin(), hit_bds.end());
    for (const auto& hb : hit_bds) out.used_bound_indices.push_back(hb.second);
    return out;
}

struct Subcube {
    int id;
    int fix_mask;
    int fix_val;
    int dim;
    U128 mask;
    U128 goal;
    std::vector<U128> stock;
    int lb; // proved LowerBin >= lb (0 if trivial)
    bool exact; // true if we proved lb is exact (found circuit of size lb)
    DagProof proof; // proof of LowerBin >= lb (valid if lb > 0 and !trivial)
};

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <n> <T_dec_or_0xHex> [--target-lb M] [--node-limit N] [--sub-limit S] [--json-out FILE]\n", argv[0]);
        return 1;
    }
    int n = std::atoi(argv[1]);
    if (n < 1 || n > 7) {
        std::fprintf(stderr, "n must be in 1..7\n");
        return 1;
    }
    std::string tstr = argv[2];
    U128 T = (tstr.size() >= 2 && tstr[0] == '0' && (tstr[1] == 'x' || tstr[1] == 'X'))
                 ? hex_to_u128(tstr)
                 : dec_to_u128(tstr);

    int target_lb = -1;
    int root_node_limit = 8000;
    int sub_node_limit = 1500;
    std::string json_out;

    for (int i = 3; i < argc; ++i) {
        if (std::strcmp(argv[i], "--target-lb") == 0 && i + 1 < argc) target_lb = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--node-limit") == 0 && i + 1 < argc) root_node_limit = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--sub-limit") == 0 && i + 1 < argc) sub_node_limit = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
    }

    int N = 1 << n;
    U128 fullMask = (n == 7) ? (~U128(0)) : ((U128(1) << N) - 1);
    std::vector<U128> rawVars(n, 0);
    for (int i = 0; i < n; ++i) {
        U128 w = 0;
        for (int x = 0; x < N; ++x) {
            if ((x >> i) & 1) w |= (U128(1) << x);
        }
        rawVars[i] = w;
    }

    // Generate all 3^n subcubes ordered by dimension d = 0..n
    std::vector<Subcube> subs;
    std::unordered_map<int, int> key_to_id; // (fix_mask << 8) | fix_val -> id
    for (int dim = 1; dim <= n; ++dim) {
        int nfix = n - dim;
        for (int fm = 0; fm < (1 << n); ++fm) {
            if (__builtin_popcount(fm) != nfix) continue;
            // iterate all submasks fv of fm
            for (int fv = fm; ; fv = (fv - 1) & fm) {
                U128 m = 0;
                for (int x = 0; x < N; ++x) {
                    if ((x & fm) == fv) m |= (U128(1) << x);
                }
                U128 g = canon(m, T);
                if (g != 0) {
                    Subcube sc;
                    sc.id = (int)subs.size();
                    sc.fix_mask = fm;
                    sc.fix_val = fv;
                    sc.dim = dim;
                    sc.mask = m;
                    sc.goal = g;
                    sc.lb = 0;
                    sc.exact = false;
                    for (int i = 0; i < n; ++i) {
                        if (!(fm & (1 << i))) {
                            U128 w = canon(m, rawVars[i]);
                            if (w != 0 && !contains_u128(sc.stock, w)) sc.stock.push_back(w);
                        }
                    }
                    if (contains_u128(sc.stock, g)) {
                        sc.lb = 0;
                        sc.exact = true;
                    }
                    key_to_id[(fm << 8) | fv] = sc.id;
                    subs.push_back(std::move(sc));
                }
                if (fv == 0) break;
            }
        }
    }

    int root_id = -1;
    auto rit = key_to_id.find(0);
    if (rit == key_to_id.end()) {
        std::fprintf(stderr, "Target function is constant!\n");
        return 2;
    }
    root_id = rit->second;

    // Bottom-up DP over subcubes!
    std::vector<HistStep> root_circuit_hist;
    for (size_t idx = 0; idx < subs.size(); ++idx) {
        Subcube& sc = subs[idx];
        if (sc.exact) continue;

        // Collect strict subcubes of sc with dim' >= max(2, sc.dim - 2) (or all if sc.dim <= 4)
        std::vector<Bound> cands;
        int max_face_lb = 0;
        for (int j = 0; j < (int)idx; ++j) {
            const Subcube& ch = subs[j];
            if (ch.lb <= 0) continue;
            // ch is a subcube of sc iff (ch.fix_mask & sc.fix_mask) == sc.fix_mask && (ch.fix_val & sc.fix_mask) == sc.fix_val
            if ((ch.fix_mask & sc.fix_mask) != sc.fix_mask) continue;
            if ((ch.fix_val & sc.fix_mask) != sc.fix_val) continue;
            if (ch.dim == sc.dim - 1 && ch.lb > max_face_lb) max_face_lb = ch.lb;
            if (sc.dim <= 5 || ch.dim >= sc.dim - 2) {
                cands.push_back(Bound{ch.id, ch.mask, ch.stock, ch.lb, ch.goal});
            }
        }
        // Sort candidates: highest lb first, then highest dim first, then fewest nodes
        std::sort(cands.begin(), cands.end(), [&](const Bound& a, const Bound& b) {
            if (a.lower != b.lower) return a.lower > b.lower;
            if (subs[a.sub_id].dim != subs[b.sub_id].dim) return subs[a.sub_id].dim > subs[b.sub_id].dim;
            return subs[a.sub_id].proof.forest.size() < subs[b.sub_id].proof.forest.size();
        });
        // Keep top 48 candidates to keep boundCloses super fast
        if (cands.size() > 48) cands.resize(48);

        int limit = (sc.id == root_id) ? root_node_limit :
                    (sc.dim <= 3 ? 300 : (sc.dim == 4 ? sub_node_limit : sub_node_limit * 2));

        // If this is the root and target_lb is specified, test target_lb - 1 directly first!
        if (sc.id == root_id && target_lb > 0) {
            int fuel = target_lb - 1;
            DagProof p = run_dag(sc.mask, sc.stock, sc.goal, fuel, cands, limit);
            if (p.status == DagProof::PROVED) {
                // Re-run with ONLY used bounds to keep links minimal and clean
                std::vector<Bound> used_bds;
                for (int uid : p.used_bound_indices) {
                    const Subcube& ch = subs[uid];
                    used_bds.push_back(Bound{ch.id, ch.mask, ch.stock, ch.lb, ch.goal});
                }
                sc.lb = target_lb;
                sc.proof = std::move(p);
                // Quick probe at fuel=target_lb to see if exact_dag finds a witness circuit for free!
                DagProof p_wit = run_dag(sc.mask, sc.stock, sc.goal, target_lb, cands, limit);
                if (p_wit.status == DagProof::FOUND_CIRCUIT) {
                    root_circuit_hist = std::move(p_wit.circuit_hist);
                    sc.exact = true;
                }
            } else if (p.status == DagProof::FOUND_CIRCUIT) {
                sc.lb = 0; // failed target_lb because circuit of <= target_lb-1 binary gates exists!
                sc.exact = true;
                sc.proof = std::move(p);
            } else {
                sc.lb = max_face_lb;
            }
            break;
        }

        // Otherwise, increment fuel starting from max(0, max_face_lb - 1)
        int start_fuel = (max_face_lb > 0) ? (max_face_lb - 1) : 0;
        // Quick check: if max_face_lb > 0, test fuel = max_face_lb first (0-node lift!)
        if (max_face_lb > 0) {
            DagProof p = run_dag(sc.mask, sc.stock, sc.goal, max_face_lb, cands, limit);
            if (p.status == DagProof::PROVED) {
                sc.lb = max_face_lb + 1;
                sc.proof = std::move(p);
                start_fuel = max_face_lb + 1;
            } else if (p.status == DagProof::FOUND_CIRCUIT) {
                if (sc.id == root_id) root_circuit_hist = std::move(p.circuit_hist);
                // Try max_face_lb - 1
                DagProof p0 = run_dag(sc.mask, sc.stock, sc.goal, max_face_lb - 1, cands, limit);
                if (p0.status == DagProof::PROVED) {
                    sc.lb = max_face_lb;
                    sc.proof = std::move(p0);
                }
                sc.exact = true;
                continue;
            } else {
                start_fuel = max_face_lb - 1;
            }
        }

        for (int fuel = start_fuel; fuel <= 12; ++fuel) {
            if (sc.id != root_id && target_lb > 0 && fuel >= target_lb) break;
            DagProof p = run_dag(sc.mask, sc.stock, sc.goal, fuel, cands, limit);
            if (p.status == DagProof::PROVED) {
                sc.lb = fuel + 1;
                sc.proof = std::move(p);
            } else if (p.status == DagProof::FOUND_CIRCUIT) {
                if (sc.id == root_id) root_circuit_hist = std::move(p.circuit_hist);
                sc.exact = true;
                break;
            } else {
                break;
            }
        }
    }

    const Subcube& root = subs[root_id];
    if (target_lb > 0 && root.lb < target_lb) {
        if (root.proof.status == DagProof::FOUND_CIRCUIT) {
            std::printf("RESULT FOUND_CIRCUIT binCost<=%d\n", target_lb - 1);
            return 10;
        } else {
            std::printf("RESULT LIMIT proved_lb=%d target=%d\n", root.lb, target_lb);
            return 20;
        }
    }

    // Collect reachable subcubes from root in topological order
    std::vector<int> active;
    std::unordered_set<int> vis;
    auto dfs = [&](auto& self, int id) -> void {
        if (vis.count(id)) return;
        vis.insert(id);
        for (int uid : subs[id].proof.used_bound_indices) {
            self(self, uid);
        }
        active.push_back(id);
    };
    dfs(dfs, root_id);

    size_t total_nodes = 0;
    size_t total_links = 0;
    for (int id : active) {
        total_nodes += subs[id].proof.forest.size();
        for (const auto& l : subs[id].proof.links) total_links += l.size();
    }
    std::printf("RESULT PROVED lb=%d subcubes=%zu nodes=%zu links=%zu\n",
                root.lb, active.size(), total_nodes, total_links);

    if (!json_out.empty()) {
        std::ofstream f(json_out);
        f << "{\n";
        f << "  \"n\": " << n << ",\n";
        f << "  \"target\": \"0x" << u128_to_hex(T) << "\",\n";
        f << "  \"fullMask\": \"0x" << u128_to_hex(fullMask) << "\",\n";
        f << "  \"lb\": " << root.lb << ",\n";
        f << "  \"exact\": " << (root.exact ? "true" : "false") << ",\n";
        f << "  \"circuit_hist\": [";
        for (size_t j = 0; j < root_circuit_hist.size(); ++j) {
            if (j) f << ", ";
            f << "[\"0x" << u128_to_hex(root_circuit_hist[j].w)
              << "\", \"0x" << u128_to_hex(root_circuit_hist[j].a)
              << "\", \"0x" << u128_to_hex(root_circuit_hist[j].b) << "\"]";
        }
        f << "],\n";
        f << "  \"root_id\": " << root_id << ",\n";
        f << "  \"subcubes\": [\n";
        for (size_t ai = 0; ai < active.size(); ++ai) {
            const Subcube& sc = subs[active[ai]];
            f << "    {\n";
            f << "      \"id\": " << sc.id << ",\n";
            f << "      \"dim\": " << sc.dim << ",\n";
            f << "      \"mask\": \"0x" << u128_to_hex(sc.mask) << "\",\n";
            f << "      \"goal\": \"0x" << u128_to_hex(sc.goal) << "\",\n";
            f << "      \"lb\": " << sc.lb << ",\n";
            f << "      \"fuel\": " << sc.proof.fuel << ",\n";
            f << "      \"stock\": [";
            for (size_t j = 0; j < sc.stock.size(); ++j) {
                if (j) f << ", ";
                f << "\"0x" << u128_to_hex(sc.stock[j]) << "\"";
            }
            f << "],\n";
            f << "      \"bds\": [";
            for (size_t j = 0; j < sc.proof.used_bound_indices.size(); ++j) {
                if (j) f << ", ";
                f << sc.proof.used_bound_indices[j];
            }
            f << "],\n";
            f << "      \"forest\": [";
            for (size_t j = 0; j < sc.proof.forest.size(); ++j) {
                if (j) f << ", ";
                f << "[" << sc.proof.forest[j].first << "," << sc.proof.forest[j].second << "]";
            }
            f << "],\n";
            f << "      \"links\": [";
            for (size_t p = 0; p < sc.proof.links.size(); ++p) {
                if (p) f << ", ";
                f << "[";
                for (size_t j = 0; j < sc.proof.links[p].size(); ++j) {
                    if (j) f << ",";
                    f << "[" << sc.proof.links[p][j].first << "," << sc.proof.links[p][j].second << "]";
                }
                f << "]";
            }
            f << "]\n";
            f << "    }" << (ai + 1 < active.size() ? "," : "") << "\n";
        }
        f << "  ]\n";
        f << "}\n";
    }
    return 0;
}
