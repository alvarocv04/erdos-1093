// High-speed exhaustive solver for Erdős Problem #1093.
//
// Finds ALL pairs (n, k) with 2*k <= n, good C(n, k) (no prime p <= k divides C(n, k)),
// and deficiency d(n, k) >= 1 (at least one k-smooth integer in (n-k, n]).
//
// Exact reductions used (all elementary-rigorous and cross-validated):
//   1. Theorem A: every k-smooth m = n - r (0 <= r < k) divides L_k = lcm(1..k).
//   2. Theorem B+: for fixed (k, r, p) and exponent e = v_p(m) >= 1:
//        - if p^e > max(r, k-1-r): require e + sum_{j!=r} v_p(|r-j|) == v_p(k!)
//        - else: require e + sum_{j!=r} min(v_p(|r-j|), e) <= v_p(k!).
//   3. Exact Kummer mod p^{e_p+1}: since k < p^{e_p+1} (e_p = floor(log_p k)),
//        p !| C(n, k)  <==>  n mod p^{e_p+1} in R_p(k).
//   4. Exact MITM modulo Q = prod_{q in S_Q} q^{e_q+1} (Mode 1):
//        Split primes <= k into P_L (containing all S_Q) and P_R (all coprime to Q).
//        Then m_L * m_R == t - r (mod Q)  <==>  m_L == (t - r) * m_R^{-1} (mod Q).
//        Store m_L in a flat table indexed by m_L mod Q, probe with each m_R and t in R_Q(k).
//        For every hit, check ALL remaining primes p <= k using exact residues mod p^{e_p+1}!
//
// Compile: g++ -O3 -march=native -pthread search_1093.cpp -o search_1093 -lgmp
// Usage:
//   ./search_1093 <mode:0=thmA,1=mitm> <k_min> <k_max> [threads=16] [out_csv]

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <gmp.h>
#include <iostream>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = uint64_t;
using u32 = uint32_t;
using u128 = __uint128_t;

// Minimal exact unsigned 512-bit integer (handles L_k up to k <= 340).
struct U512 {
    u64 w[8] = {0, 0, 0, 0, 0, 0, 0, 0};

    static U512 from_u64(u64 x) {
        U512 r;
        r.w[0] = x;
        return r;
    }

    U512 mul_u64(u64 m) const {
        U512 r;
        u128 carry = 0;
        for (int i = 0; i < 8; ++i) {
            u128 cur = (u128)w[i] * m + carry;
            r.w[i] = (u64)cur;
            carry = cur >> 64;
        }
        if (carry != 0) {
            fprintf(stderr, "FATAL: U512 overflow in mul_u64!\n");
            exit(3);
        }
        return r;
    }

    U512 mul(const U512& b) const {
        U512 r;
        for (int i = 0; i < 8; ++i) {
            if (w[i] == 0) continue;
            u128 carry = 0;
            for (int j = 0; j < 8; ++j) {
                if (b.w[j] == 0 && carry == 0) continue;
                if (i + j >= 8) {
                    fprintf(stderr, "FATAL: U512 overflow in mul!\n");
                    exit(3);
                }
                u128 cur = (u128)w[i] * b.w[j] + r.w[i + j] + carry;
                r.w[i + j] = (u64)cur;
                carry = cur >> 64;
            }
            if (carry != 0) {
                fprintf(stderr, "FATAL: U512 carry overflow in mul!\n");
                exit(3);
            }
        }
        return r;
    }

    U512 add_u64(u64 x) const {
        U512 r = *this;
        u128 carry = x;
        for (int i = 0; i < 8 && carry; ++i) {
            u128 cur = (u128)r.w[i] + carry;
            r.w[i] = (u64)cur;
            carry = cur >> 64;
        }
        if (carry != 0) {
            fprintf(stderr, "FATAL: U512 overflow in add_u64!\n");
            exit(3);
        }
        return r;
    }

    u32 mod_u32(u32 m) const {
        u128 rem = 0;
        for (int i = 7; i >= 0; --i) {
            rem = ((rem << 64) | w[i]) % m;
        }
        return (u32)rem;
    }

    bool operator<(const U512& o) const {
        for (int i = 7; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }
    bool operator==(const U512& o) const {
        return memcmp(w, o.w, sizeof(w)) == 0;
    }

    std::string to_dec() const {
        mpz_t z;
        mpz_init(z);
        mpz_import(z, 8, -1, sizeof(u64), 0, 0, w);
        char* s = mpz_get_str(nullptr, 10, z);
        std::string res(s);
        free(s);
        mpz_clear(z);
        return res;
    }
};

static std::vector<int> sieve_primes(int k) {
    if (k < 2) return {};
    std::vector<char> is_p(k + 1, 1);
    is_p[0] = is_p[1] = 0;
    for (int i = 2; i * i <= k; ++i)
        if (is_p[i])
            for (int j = i * i; j <= k; j += i) is_p[j] = 0;
    std::vector<int> ps;
    for (int i = 2; i <= k; ++i)
        if (is_p[i]) ps.push_back(i);
    return ps;
}

static int vp_int(int x, int p) {
    int c = 0;
    while (x % p == 0) { x /= p; ++c; }
    return c;
}

static int vp_fact(int k, int p) {
    int c = 0;
    for (int pw = p; pw <= k; ) {
        c += k / pw;
        if (pw > k / p) break;
        pw *= p;
    }
    return c;
}

static int floor_log(int k, int p) {
    int e = 0;
    for (int pw = p; pw <= k; ) {
        ++e;
        if (pw > k / p) break;
        pw *= p;
    }
    return e;
}

static u64 mod_inv_u64(u64 a, u64 m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r != 1) return 0;
    if (t < 0) t += (int64_t)m;
    return (u64)t;
}

struct PrimeInfo {
    int p;
    int e_max;          // floor(log_p k)
    u32 mod;            // p^{e_max + 1}
    std::vector<uint8_t> allowed;     // size mod
    std::vector<u32> allowed_list;
    std::vector<u64> p_pows;          // p^0 .. p^{e_max}
    double frac;
};

static PrimeInfo make_prime_info(int k, int p) {
    PrimeInfo pi;
    pi.p = p;
    pi.e_max = floor_log(k, p);
    u64 m = 1;
    pi.p_pows.push_back(1);
    for (int i = 0; i < pi.e_max; ++i) {
        m *= (u64)p;
        pi.p_pows.push_back(m);
    }
    m *= (u64)p;
    pi.mod = (u32)m;
    pi.allowed.assign(pi.mod, 0);

    std::vector<int> kdig;
    int tk = k;
    for (int i = 0; i <= pi.e_max; ++i) {
        kdig.push_back(tk % p);
        tk /= p;
    }
    for (u32 res = 0; res < pi.mod; ++res) {
        u32 tr = res;
        bool ok = true;
        for (int d : kdig) {
            if ((int)(tr % p) < d) { ok = false; break; }
            tr /= p;
        }
        if (ok) {
            pi.allowed[res] = 1;
            pi.allowed_list.push_back(res);
        }
    }
    pi.frac = (double)pi.allowed_list.size() / (double)pi.mod;
    return pi;
}

static std::vector<int> theorem_b_exps(int k, int r, int p, int e_max) {
    int Mr = std::max(r, k - 1 - r);
    int vk = vp_fact(k, p);
    // ELS93 Lemma 2: m = n - r divides k * C(k-1, r) = k! / (r! * (k-1-r)!),
    // so v_p(m) <= v_els = v_p(k!) - v_p(r!) - v_p((k-1-r)!) <= floor(log_p k).
    int v_els = vk - vp_fact(r, p) - vp_fact(k - 1 - r, p);
    int e_lim = std::min(e_max, v_els);
    std::vector<int> vdiffs;
    vdiffs.reserve(k - 1);
    for (int j = 0; j < k; ++j) {
        if (j == r) continue;
        vdiffs.push_back(vp_int(std::abs(r - j), p));
    }
    std::vector<int> out;
    u64 pw = 1;
    for (int e = 0; e <= e_lim; ++e) {
        if (e == 0) {
            out.push_back(0);
        } else if (pw > (u64)Mr) {
            // Exact equality: v_p(n - j) = v_p(|r - j|) for all j != r
            if (e == v_els) out.push_back(e);
        } else {
            int min_v = e;
            for (int v : vdiffs) min_v += std::min(v, e);
            if (min_v <= vk) out.push_back(e);
        }
        if (e < e_lim) pw *= (u64)p;
    }
    return out;
}

// Compute exact deficiency of (n, k) given primes <= k.
static int compute_deficiency(const U512& n, int k, const std::vector<PrimeInfo>& pis) {
    mpz_t nz, x;
    mpz_init(nz);
    mpz_init(x);
    mpz_import(nz, 8, -1, sizeof(u64), 0, 0, n.w);
    int def = 0;
    for (int i = 0; i < k; ++i) {
        mpz_sub_ui(x, nz, (unsigned long)i);
        for (const auto& pi : pis) {
            unsigned long p = (unsigned long)pi.p;
            while (mpz_divisible_ui_p(x, p)) {
                mpz_divexact_ui(x, x, p);
            }
        }
        if (mpz_cmp_ui(x, 1) == 0) ++def;
    }
    mpz_clear(nz);
    mpz_clear(x);
    return def;
}

static bool check_all_kummer(const U512& n, const std::vector<PrimeInfo>& pis) {
    for (const auto& pi : pis) {
        u32 rem = n.mod_u32(pi.mod);
        if (!pi.allowed[rem]) return false;
    }
    return true;
}

static bool check_good_direct_gmp(const U512& n, int k, const std::vector<PrimeInfo>& pis) {
    // Double-check with exact Legendre valuation on GMP
    mpz_t nz, x;
    mpz_init(nz);
    mpz_init(x);
    mpz_import(nz, 8, -1, sizeof(u64), 0, 0, n.w);
    bool ok = true;
    for (const auto& pi : pis) {
        int p = pi.p;
        int v_num = 0;
        for (int i = 0; i < k; ++i) {
            mpz_sub_ui(x, nz, (unsigned long)i);
            while (mpz_divisible_ui_p(x, (unsigned long)p)) {
                mpz_divexact_ui(x, x, (unsigned long)p);
                ++v_num;
            }
        }
        int v_den = vp_fact(k, p);
        if (v_num != v_den) { ok = false; break; }
    }
    mpz_clear(nz);
    mpz_clear(x);
    return ok;
}

struct FoundSol {
    std::string n_dec;
    int k;
    int d;
    bool operator<(const FoundSol& o) const {
        if (k != o.k) return k < o.k;
        if (n_dec.size() != o.n_dec.size()) return n_dec.size() < o.n_dec.size();
        return n_dec < o.n_dec;
    }
    bool operator==(const FoundSol& o) const {
        return k == o.k && n_dec == o.n_dec;
    }
};

// Mode 0: Unpruned Theorem A (single pass over m | L_k, test all r in [0, k-1])
static std::vector<FoundSol> solve_k_thmA(int k, const std::vector<PrimeInfo>& pis) {
    // Check primes sorted by smallest frac first for fast rejection
    std::vector<int> check_order(pis.size());
    std::iota(check_order.begin(), check_order.end(), 0);
    std::sort(check_order.begin(), check_order.end(), [&](int a, int b) {
        return pis[a].frac < pis[b].frac;
    });

    int P = (int)pis.size();
    std::vector<u32> mods(P), cur_rem(P, 0);
    for (int i = 0; i < P; ++i) mods[i] = pis[i].mod;

    std::vector<FoundSol> found;
    U512 min_n = U512::from_u64((u64)(2 * k));

    std::function<void(int, const U512&)> dfs = [&](int idx, const U512& m) {
        if (idx == P) {
            for (int r = 0; r < k; ++r) {
                bool ok = true;
                for (int ci : check_order) {
                    u32 nrem = (m.mod_u32(pis[ci].mod) + (u32)r) % pis[ci].mod;
                    if (!pis[ci].allowed[nrem]) { ok = false; break; }
                }
                if (ok) {
                    U512 n = m.add_u64((u64)r);
                    if (!(n < min_n)) {
                        int d = compute_deficiency(n, k, pis);
                        found.push_back({n.to_dec(), k, d});
                    }
                }
            }
            return;
        }
        for (int e = 0; e <= pis[idx].e_max; ++e) {
            dfs(idx + 1, m.mul_u64(pis[idx].p_pows[e]));
        }
    };
    dfs(0, U512::from_u64(1));
    std::sort(found.begin(), found.end());
    found.erase(std::unique(found.begin(), found.end()), found.end());
    return found;
}

// Helper: enumerate all products of prime powers into a vector (with precomputed rem mod Q).
struct FactorEntry {
    U512 val;
    u32 rem_q;
};

static void gen_factors_with_rem(
    int idx,
    const std::vector<std::vector<u64>>& pow_lists,
    const U512& cur,
    u32 cur_rem,
    u32 Q,
    std::vector<FactorEntry>& out
) {
    if (idx == (int)pow_lists.size()) {
        out.push_back({cur, cur_rem});
        return;
    }
    for (u64 pw : pow_lists[idx]) {
        u32 nr = (u32)(((u64)cur_rem * (pw % Q)) % Q);
        gen_factors_with_rem(idx + 1, pow_lists, cur.mul_u64(pw), nr, Q, out);
    }
}

// Choose Q primes (lowest frac) and split ALL primes into P_L (contains Q primes) and P_R (coprime to Q).
// We optimize for minimal estimated work: |L| + |R| * |R_Q| (subject to |Q| <= Q_MAX).
// Returns: (q_indices, r_indices_order_not_used)
static std::vector<FoundSol> solve_k_mitm(int k, const std::vector<PrimeInfo>& pis, int num_threads, u64& total_pairs_out) {
    int P = (int)pis.size();
    std::vector<int> check_order(P);
    std::iota(check_order.begin(), check_order.end(), 0);
    std::sort(check_order.begin(), check_order.end(), [&](int a, int b) {
        return pis[a].frac < pis[b].frac;
    });

    // Small-k fast path: if tau(L_k) <= 200000, single-threaded thmA is instant
    double tau_est = 1.0;
    for (const auto& pi : pis) tau_est *= (double)(pi.e_max + 1);
    if (tau_est <= 200000.0) {
        total_pairs_out = (u64)tau_est * k;
        return solve_k_thmA(k, pis);
    }

    // Choose Q primes greedily from check_order (most restrictive first)
    // Keep Q <= 2^27 (134M) and |R_Q| <= 4096 (even better: choose subset that fits cache / minimizes probe cost).
    const u64 Q_LIMIT = 1ULL << 30; // up to 1e9 (hash table scales with size_L, not Q)
    const u64 R_LIMIT = 4096;

    // Precompute Theorem B+ allowed exponents for every (r, prime_idx)
    std::vector<std::vector<std::vector<u64>>> exp_pows(k, std::vector<std::vector<u64>>(P));
    for (int r = 0; r < k; ++r) {
        for (int i = 0; i < P; ++i) {
            auto exps = theorem_b_exps(k, r, pis[i].p, pis[i].e_max);
            for (int e : exps) exp_pows[r][i].push_back(pis[i].p_pows[e]);
        }
    }

    // For a given r, pick Q subset + (L, R) split to minimize |L| + |R| * |R_Q|
    // Simple heuristic: try first 1..5 primes from check_order that don't blow Q_LIMIT / R_LIMIT,
    // actually test top candidates ordered by (|R_i| / mod_i) with small |R_i| first!
    std::vector<int> q_cand_order(P);
    std::iota(q_cand_order.begin(), q_cand_order.end(), 0);
    std::sort(q_cand_order.begin(), q_cand_order.end(), [&](int a, int b) {
        // Favor small |R_i| and small frac
        double sa = pis[a].frac * std::pow((double)pis[a].allowed_list.size(), 0.25);
        double sb = pis[b].frac * std::pow((double)pis[b].allowed_list.size(), 0.25);
        return sa < sb;
    });

    std::mutex sol_mtx;
    std::vector<FoundSol> all_found;
    std::atomic<u64> total_work{0};
    std::atomic<int> next_r{0};

    // Fast mod lookup for remaining primes (keep check_order excluding q_set)
    auto worker = [&]() {
        std::vector<FoundSol> local_found;
        u64 local_work = 0;
        U512 min_n = U512::from_u64((u64)(2 * k));

        // Thread-local flat hash/bucket table? Actually a compact open-addressing hash map
        // keyed by u32 rem_q is super fast and uses way less RAM than a 33M bucket array!
        // Key: rem_q (u32), Value: range in sorted array!
        while (true) {
            int r = next_r.fetch_add(1);
            if (r >= k) break;

            // Evaluate total B+ size for this r
            double tot_b = 1.0;
            for (int i = 0; i < P; ++i) tot_b *= (double)exp_pows[r][i].size();
            local_work += (u64)tot_b;

            // Build Q set greedily (only pick primes with mod <= Q_LIMIT and |R| reasonable)
            // We also require the remaining primes can be split so |L| >= |R| (putting Q primes in L).
            std::vector<char> in_q(P, 0);
            std::vector<int> q_idx;
            u64 Q = 1;
            u64 R_sz = 1;
            // Pick best Q primes: try adding primes from q_cand_order while it reduces estimated cost
            double best_cost = tot_b;
            for (int pi_idx : q_cand_order) {
                if (exp_pows[r][pi_idx].size() == 0) { best_cost = 0; break; }
                u64 pm = pis[pi_idx].mod;
                u64 pr = pis[pi_idx].allowed_list.size();
                if (Q > Q_LIMIT / pm) continue;
                if (R_sz * pr > R_LIMIT) continue;
                // Check if this prime strictly helps (pr / pm < 0.25 or first prime)
                if (pr * 4 >= pm && !q_idx.empty()) continue;
                in_q[pi_idx] = 1;
                q_idx.push_back(pi_idx);
                Q *= pm;
                R_sz *= pr;
                if (q_idx.size() >= 6) break;
            }
            if (best_cost == 0.0) continue;

            // Split primes into P_L (must contain all in_q) and P_R (coprime to Q).
            // Try to make |L| ~ |R| * |R_Q| (actually |L| ~ |R| * sqrt(|R_Q|) or minimize |L| + |R| * |R_Q|).
            // More precisely, putting a prime with branching factor b from R into L changes cost:
            //   |L| -> |L|*b, |R| -> |R|/b.
            // Optimal balance: |L| ≈ |R| * |R_Q|.
            std::vector<int> P_L, P_R;
            double size_L = 1.0, size_R = 1.0;
            std::vector<int> free_primes;
            for (int i = 0; i < P; ++i) {
                if (in_q[i]) {
                    P_L.push_back(i);
                    size_L *= (double)exp_pows[r][i].size();
                } else if (exp_pows[r][i].size() > 1) {
                    free_primes.push_back(i);
                } else {
                    // Fixed factor (only 1 allowed exponent): put into P_L for free
                    P_L.push_back(i);
                }
            }
            // Also check: if R_sz == 1 or P_L already tiny, greedy assign free_primes (largest branching first)
            std::sort(free_primes.begin(), free_primes.end(), [&](int a, int b) {
                return exp_pows[r][a].size() > exp_pows[r][b].size();
            });
            for (int i : free_primes) {
                double b = (double)exp_pows[r][i].size();
                // Put in L if size_L < size_R * R_sz
                if (size_L * b <= size_R * (double)R_sz * 1.5 || P_R.empty() == false && size_L < size_R * (double)R_sz) {
                    P_L.push_back(i);
                    size_L *= b;
                } else {
                    P_R.push_back(i);
                    size_R *= b;
                }
            }

            // Recompute actual choice: if tot_b <= 200000 OR q_idx.empty(), just do direct DFS with fast check!
            // Actually check estimated MITM cost:
            double mitm_cost = size_L + size_R * (double)R_sz * 2.0 + size_L * size_R * ((double)R_sz / (double)Q);
            // If direct DFS with a single small mod check (actually DFS doesn't skip unless MITM is used),
            // compare mitm_cost vs tot_b:
            if (q_idx.empty() || size_R <= 1.0 || mitm_cost >= tot_b * 0.8) {
                // Direct DFS over P_L U P_R
                std::vector<std::vector<u64>> all_pl(P);
                for (int i = 0; i < P; ++i) all_pl[i] = exp_pows[r][i];
                // Sort check_order once (already sorted by frac)
                // Keep small pre-filter modulus Q_fast = check_order[0], check_order[1]
                std::function<void(int, const U512&)> dfs = [&](int idx, const U512& m) {
                    if (idx == P) {
                        bool ok = true;
                        for (int ci : check_order) {
                            u32 nrem = (m.mod_u32(pis[ci].mod) + (u32)r) % pis[ci].mod;
                            if (!pis[ci].allowed[nrem]) { ok = false; break; }
                        }
                        if (ok) {
                            U512 n = m.add_u64((u64)r);
                            if (!(n < min_n)) {
                                int d = compute_deficiency(n, k, pis);
                                local_found.push_back({n.to_dec(), k, d});
                            }
                        }
                        return;
                    }
                    for (u64 pw : all_pl[idx]) {
                        dfs(idx + 1, m.mul_u64(pw));
                    }
                };
                dfs(0, U512::from_u64(1));
                continue;
            }

            // Build exact allowed residue list T_r = {(t - r) mod Q : t in R_Q(k)} via CRT over q_idx
            std::vector<u32> T_vals;
            T_vals.reserve((size_t)R_sz);
            T_vals.push_back(0);
            u64 cur_mod = 1;
            for (int qi : q_idx) {
                u64 pm = pis[qi].mod;
                u64 inv_cur = mod_inv_u64(cur_mod % pm, pm);
                std::vector<u32> next_vals;
                next_vals.reserve(T_vals.size() * pis[qi].allowed_list.size());
                for (u32 x : T_vals) {
                    for (u32 a : pis[qi].allowed_list) {
                        // combine x (mod cur_mod) and a (mod pm)
                        u64 diff = (a + pm - (x % pm)) % pm;
                        u64 t_step = (diff * inv_cur) % pm;
                        next_vals.push_back((u32)((u64)x + cur_mod * t_step));
                    }
                }
                T_vals.swap(next_vals);
                cur_mod *= pm;
            }
            // Shift by -r mod Q
            for (u32& tv : T_vals) {
                u64 rmod = (u64)r % Q;
                tv = (u32)(((u64)tv + Q - rmod) % Q);
            }

            // Generate left set L
            std::vector<std::vector<u64>> pl_L, pl_R;
            for (int i : P_L) pl_L.push_back(exp_pows[r][i]);
            for (int i : P_R) pl_R.push_back(exp_pows[r][i]);

            std::vector<FactorEntry> left_entries;
            left_entries.reserve((size_t)size_L + 16);
            gen_factors_with_rem(0, pl_L, U512::from_u64(1), 1 % (u32)Q, (u32)Q, left_entries);
            if (left_entries.size() >= (size_t)UINT32_MAX) {
                fprintf(stderr, "FATAL: left_entries overflow for k=%d r=%d\n", k, r);
                exit(4);
            }

            // Sort left_entries by rem_q and build open-addressing hash map: rem_q -> (start, count)
            std::sort(left_entries.begin(), left_entries.end(), [](const FactorEntry& a, const FactorEntry& b) {
                return a.rem_q < b.rem_q;
            });

            // Build power-of-2 open-addressing table for distinct rem_q
            size_t n_distinct = 0;
            for (size_t i = 0; i < left_entries.size(); ) {
                ++n_distinct;
                u32 kq = left_entries[i].rem_q;
                while (i < left_entries.size() && left_entries[i].rem_q == kq) ++i;
            }
            size_t hcap = 16;
            while (hcap < n_distinct * 2) hcap <<= 1;
            const size_t hmask = hcap - 1;
            struct HSlot { u32 key; u32 start; u32 len; };
            std::vector<HSlot> htab(hcap, {UINT32_MAX, 0, 0});
            for (size_t i = 0; i < left_entries.size(); ) {
                u32 kq = left_entries[i].rem_q;
                size_t j = i;
                while (j < left_entries.size() && left_entries[j].rem_q == kq) ++j;
                // hash kq
                size_t h = ((u64)kq * 0x9E3779B97F4A7C15ULL) >> 32;
                h &= hmask;
                while (htab[h].key != UINT32_MAX) h = (h + 1) & hmask;
                htab[h] = {kq, (u32)i, (u32)(j - i)};
                i = j;
            }

            // Remaining Kummer primes not in q_idx (sorted by frac)
            std::vector<int> rem_check;
            for (int ci : check_order) if (!in_q[ci]) rem_check.push_back(ci);

            // Compute fast pre-check: DFS over P_R and probe hash table
            std::vector<FactorEntry> right_entries;
            right_entries.reserve((size_t)size_R + 16);
            gen_factors_with_rem(0, pl_R, U512::from_u64(1), 1 % (u32)Q, (u32)Q, right_entries);

            for (const auto& re : right_entries) {
                u64 inv_r = mod_inv_u64(re.rem_q, Q);
                // inv_r must exist because every prime in P_R is not in q_idx (hence coprime to Q)
                for (u32 tv : T_vals) {
                    u32 need = (u32)(((u64)tv * inv_r) % Q);
                    size_t h = ((u64)need * 0x9E3779B97F4A7C15ULL) >> 32;
                    h &= hmask;
                    while (htab[h].key != UINT32_MAX) {
                        if (htab[h].key == need) {
                            u32 s = htab[h].start;
                            u32 e = s + htab[h].len;
                            for (u32 idx = s; idx < e; ++idx) {
                                U512 m = left_entries[idx].val.mul(re.val);
                                // Check remaining Kummer primes
                                bool ok = true;
                                for (int ci : rem_check) {
                                    u32 nrem = (m.mod_u32(pis[ci].mod) + (u32)r) % pis[ci].mod;
                                    if (!pis[ci].allowed[nrem]) { ok = false; break; }
                                }
                                if (ok) {
                                    U512 n = m.add_u64((u64)r);
                                    if (!(n < min_n)) {
                                        int d = compute_deficiency(n, k, pis);
                                        local_found.push_back({n.to_dec(), k, d});
                                    }
                                }
                            }
                            break;
                        }
                        h = (h + 1) & hmask;
                    }
                }
            }
        }

        total_work.fetch_add(local_work);
        if (!local_found.empty()) {
            std::lock_guard<std::mutex> lk(sol_mtx);
            all_found.insert(all_found.end(), local_found.begin(), local_found.end());
        }
    };

    int nt = std::min(num_threads, k);
    std::vector<std::thread> threads;
    for (int t = 0; t < nt; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    total_pairs_out = total_work.load();
    std::sort(all_found.begin(), all_found.end());
    all_found.erase(std::unique(all_found.begin(), all_found.end()), all_found.end());
    return all_found;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <mode:0=thmA,1=mitm> <k_min> <k_max> [threads=16] [out_csv]\n", argv[0]);
        return 1;
    }
    int mode = atoi(argv[1]);
    int k_min = atoi(argv[2]);
    int k_max = atoi(argv[3]);
    int threads = (argc >= 5) ? atoi(argv[4]) : 16;
    std::string out_csv = (argc >= 6) ? argv[5] : "";

    std::ofstream ofs;
    if (!out_csv.empty()) {
        ofs.open(out_csv);
        ofs << "k,n,d\n";
        ofs.flush();
    }

    auto t_start = std::chrono::steady_clock::now();
    size_t total_sols = 0, total_d2 = 0;
    for (int k = k_min; k <= k_max; ++k) {
        auto tk0 = std::chrono::steady_clock::now();
        auto ps = sieve_primes(k);
        std::vector<PrimeInfo> pis;
        pis.reserve(ps.size());
        for (int p : ps) pis.push_back(make_prime_info(k, p));

        u64 work = 0;
        std::vector<FoundSol> sols;
        if (mode == 0) {
            sols = solve_k_thmA(k, pis);
        } else {
            sols = solve_k_mitm(k, pis, threads, work);
        }

        // Direct GMP verification of every found solution
        for (const auto& s : sols) {
            mpz_t z;
            mpz_init_set_str(z, s.n_dec.c_str(), 10);
            U512 u;
            size_t cnt = 0;
            mpz_export(u.w, &cnt, -1, sizeof(u64), 0, 0, z);
            mpz_clear(z);
            if (!check_good_direct_gmp(u, k, pis)) {
                fprintf(stderr, "FATAL: direct GMP verification FAILED for k=%d n=%s\n", k, s.n_dec.c_str());
                return 2;
            }
            if (ofs.is_open()) {
                ofs << k << "," << s.n_dec << "," << s.d << "\n";
            }
        }
        if (ofs.is_open()) ofs.flush();

        int d1 = 0, d2 = 0;
        std::string d2_str;
        for (const auto& s : sols) {
            if (s.d == 1) ++d1;
            else if (s.d >= 2) {
                ++d2;
                if (!d2_str.empty()) d2_str += ", ";
                d2_str += "(" + s.n_dec + ",d=" + std::to_string(s.d) + ")";
            }
        }
        total_sols += sols.size();
        total_d2 += d2;

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - tk0).count();
        printf("k=%3d | %7.3fs | work=%13llu | total=%3zu (d=1:%3d, d>=2:%2d)",
               k, dt, (unsigned long long)work, sols.size(), d1, d2);
        if (!d2_str.empty()) printf(" | d>=2: %s", d2_str.c_str());
        printf("\n");
        fflush(stdout);
    }
    double total_dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    printf("DONE k=%d..%d in %.2fs | total_sols=%zu (d>=2: %zu)\n",
           k_min, k_max, total_dt, total_sols, total_d2);
    return 0;
}
