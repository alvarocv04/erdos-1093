// Completely independent GMP-only audit solver for Erdős Problem #1093.
//
// Zero shared code with search_1093.cpp:
//   - No U512 (uses pure GMP mpz_t everywhere).
//   - No Meet-in-the-Middle hash table, no CRT shifting.
//   - Two clean modes:
//       mode A <k_min> <k_max> [threads] [out_csv]
//         Unpruned Theorem A: enumerate ALL divisors m | L_k, test every r in [0, k-1]
//         with direct Kummer base-p digit check, then verify goodness & deficiency directly.
//       mode B <k> <r_min> <r_max> [threads]
//         Direct Theorem B+ DFS for fixed (k, r) with NO MITM, printing every found (k, n, d, r).
//
// Compile: g++ -O3 -pthread audit_independent.cpp -o audit_independent -lgmp

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <gmp.h>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <utility>
#include <vector>

static std::vector<int> list_primes(int k) {
    std::vector<int> ps;
    for (int x = 2; x <= k; ++x) {
        bool ok = true;
        for (int d = 2; d * d <= x; ++d) {
            if (x % d == 0) { ok = false; break; }
        }
        if (ok) ps.push_back(x);
    }
    return ps;
}

static int vp_i(int x, int p) {
    int c = 0;
    while (x % p == 0) { x /= p; ++c; }
    return c;
}

static int vp_fact(int k, int p) {
    int s = 0;
    for (int q = p; q <= k; ) {
        s += k / q;
        if (q > k / p) break;
        q *= p;
    }
    return s;
}

static int max_exp(int k, int p) {
    int e = 0;
    for (int q = p; q <= k; ) {
        ++e;
        if (q > k / p) break;
        q *= p;
    }
    return e;
}

// Direct base-p Kummer no-carry check on mpz_t n:
// p !| C(n, k) iff for every digit position j, digit_p(n, j) >= digit_p(k, j).
static bool kummer_ok_direct(const mpz_t n, int k, int p) {
    mpz_t tn;
    mpz_init_set(tn, n);
    int tk = k;
    bool ok = true;
    while (tk > 0) {
        unsigned long dn = mpz_fdiv_ui(tn, (unsigned long)p);
        unsigned long dk = (unsigned long)(tk % p);
        if (dn < dk) { ok = false; break; }
        mpz_fdiv_q_ui(tn, tn, (unsigned long)p);
        tk /= p;
    }
    mpz_clear(tn);
    return ok;
}

static bool good_direct_legendre(const mpz_t n, int k, const std::vector<int>& ps) {
    if (mpz_cmp_ui(n, (unsigned long)(2 * k)) < 0) return false;
    mpz_t tmp;
    mpz_init(tmp);
    bool ok = true;
    for (int p : ps) {
        int v_num = 0;
        for (int i = 0; i < k; ++i) {
            mpz_sub_ui(tmp, n, (unsigned long)i);
            while (mpz_divisible_ui_p(tmp, (unsigned long)p)) {
                mpz_divexact_ui(tmp, tmp, (unsigned long)p);
                ++v_num;
            }
        }
        if (v_num != vp_fact(k, p)) { ok = false; break; }
    }
    mpz_clear(tmp);
    return ok;
}

static int deficiency_direct(const mpz_t n, int k, const std::vector<int>& ps) {
    mpz_t tmp;
    mpz_init(tmp);
    int cnt = 0;
    for (int i = 0; i < k; ++i) {
        mpz_sub_ui(tmp, n, (unsigned long)i);
        for (int p : ps) {
            while (mpz_divisible_ui_p(tmp, (unsigned long)p)) {
                mpz_divexact_ui(tmp, tmp, (unsigned long)p);
            }
        }
        if (mpz_cmp_ui(tmp, 1) == 0) ++cnt;
    }
    mpz_clear(tmp);
    return cnt;
}

static std::string mpz_to_str(const mpz_t z) {
    char* s = mpz_get_str(nullptr, 10, z);
    std::string out(s);
    free(s);
    return out;
}

// Mode A: Unpruned Theorem A (all m | L_k, all r in [0, k-1]), GMP-only.
static int run_mode_A(int k_min, int k_max, int threads, const std::string& out_csv) {
    std::ofstream ofs;
    if (!out_csv.empty()) {
        ofs.open(out_csv);
        ofs << "k,n,d\n";
    }
    for (int k = k_min; k <= k_max; ++k) {
        auto t0 = std::chrono::steady_clock::now();
        auto ps = list_primes(k);
        int P = (int)ps.size();
        std::vector<int> emax(P);
        std::vector<std::vector<unsigned long>> ppow(P);
        for (int i = 0; i < P; ++i) {
            emax[i] = max_exp(k, ps[i]);
            unsigned long v = 1;
            ppow[i].push_back(1);
            for (int e = 0; e < emax[i]; ++e) {
                v *= (unsigned long)ps[i];
                ppow[i].push_back(v);
            }
        }
        // Check Kummer mod for fast filtering via precomputed p^{e_max+1} tables
        // (computed independently here without sharing any code)
        struct ModTab { int p; unsigned long mod; std::vector<uint8_t> ok; };
        std::vector<ModTab> tabs;
        for (int i = 0; i < P; ++i) {
            int p = ps[i];
            unsigned long mod = ppow[i].back() * (unsigned long)p;
            std::vector<uint8_t> ok(mod, 0);
            mpz_t z;
            mpz_init(z);
            for (unsigned long r = 0; r < mod; ++r) {
                mpz_set_ui(z, r);
                if (kummer_ok_direct(z, k, p)) ok[r] = 1;
            }
            mpz_clear(z);
            tabs.push_back({p, mod, std::move(ok)});
        }
        // Order check by sparsest first
        std::vector<int> corder(P);
        for (int i = 0; i < P; ++i) corder[i] = i;
        std::sort(corder.begin(), corder.end(), [&](int a, int b) {
            double fa = 0, fb = 0;
            for (auto x : tabs[a].ok) fa += x;
            for (auto x : tabs[b].ok) fb += x;
            return (fa / tabs[a].mod) < (fb / tabs[b].mod);
        });

        // Parallelize across the product of the last few primes (largest primes, e_max = 1)
        int split = std::max(0, P - 8);
        std::vector<std::string> init_prefixes;
        // Generate all prefixes from indices [split, P)
        std::vector<mpz_t*> prefixes;
        auto gen_pref = [&](auto& self, int idx, mpz_t cur) -> void {
            if (idx == P) {
                mpz_t* copy = (mpz_t*)malloc(sizeof(mpz_t));
                mpz_init_set(*copy, cur);
                prefixes.push_back(copy);
                return;
            }
            mpz_t nxt;
            mpz_init(nxt);
            for (unsigned long pw : ppow[idx]) {
                mpz_mul_ui(nxt, cur, pw);
                self(self, idx + 1, nxt);
            }
            mpz_clear(nxt);
        };
        mpz_t one; mpz_init_set_ui(one, 1);
        gen_pref(gen_pref, split, one);
        mpz_clear(one);

        std::atomic<size_t> next_idx{0};
        std::mutex mtx;
        std::set<std::pair<std::string, int>> found;

        auto worker = [&]() {
            mpz_t m, n;
            mpz_init(m);
            mpz_init(n);
            std::vector<unsigned long> m_rems(P);
            std::vector<std::pair<std::string, int>> local;
            while (true) {
                size_t pi = next_idx.fetch_add(1);
                if (pi >= prefixes.size()) break;
                auto dfs = [&](auto& self, int idx, const mpz_t cur) -> void {
                    if (idx == split) {
                        for (int ci : corder) {
                            m_rems[ci] = mpz_fdiv_ui(cur, tabs[ci].mod);
                        }
                        for (int r = 0; r < k; ++r) {
                            bool ok = true;
                            for (int ci : corder) {
                                unsigned long nr = (m_rems[ci] + (unsigned long)r) % tabs[ci].mod;
                                if (!tabs[ci].ok[nr]) { ok = false; break; }
                            }
                            if (ok) {
                                mpz_add_ui(n, cur, (unsigned long)r);
                                if (mpz_cmp_ui(n, (unsigned long)(2 * k)) >= 0) {
                                    if (!good_direct_legendre(n, k, ps)) {
                                        fprintf(stderr, "FATAL: direct Legendre mismatch at k=%d\n", k);
                                        exit(2);
                                    }
                                    int d = deficiency_direct(n, k, ps);
                                    local.push_back({mpz_to_str(n), d});
                                }
                            }
                        }
                        return;
                    }
                    mpz_t nxt;
                    mpz_init(nxt);
                    for (unsigned long pw : ppow[idx]) {
                        mpz_mul_ui(nxt, cur, pw);
                        self(self, idx + 1, nxt);
                    }
                    mpz_clear(nxt);
                };
                dfs(dfs, 0, *prefixes[pi]);
            }
            mpz_clear(m);
            mpz_clear(n);
            if (!local.empty()) {
                std::lock_guard<std::mutex> lk(mtx);
                for (auto& x : local) found.insert(x);
            }
        };

        int nt = std::min(threads, (int)prefixes.size());
        std::vector<std::thread> ths;
        for (int t = 0; t < nt; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
        for (mpz_t* p : prefixes) { mpz_clear(*p); free(p); }

        std::vector<std::pair<std::string, int>> sorted_found(found.begin(), found.end());
        std::sort(sorted_found.begin(), sorted_found.end(), [](const auto& a, const auto& b) {
            if (a.first.size() != b.first.size()) return a.first.size() < b.first.size();
            return a.first < b.first;
        });
        for (const auto& [ns, d] : sorted_found) {
            if (ofs.is_open()) ofs << k << "," << ns << "," << d << "\n";
        }
        if (ofs.is_open()) ofs.flush();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("[AUDIT-A] k=%2d | %7.3fs | total=%zu\n", k, dt, sorted_found.size());
        fflush(stdout);
    }
    return 0;
}

// Mode B: Direct Theorem B+ DFS (NO MITM, pure GMP) for fixed k, r in [r_min, r_max]
static int run_mode_B(int k, int r_min, int r_max, int threads) {
    auto ps = list_primes(k);
    int P = (int)ps.size();
    struct ModTab { int p; unsigned long mod; std::vector<uint8_t> ok; };
    std::vector<ModTab> tabs;
    std::vector<std::vector<unsigned long>> ppow(P);
    for (int i = 0; i < P; ++i) {
        int p = ps[i];
        int em = max_exp(k, p);
        unsigned long v = 1;
        ppow[i].push_back(1);
        for (int e = 0; e < em; ++e) { v *= (unsigned long)p; ppow[i].push_back(v); }
        unsigned long mod = ppow[i].back() * (unsigned long)p;
        std::vector<uint8_t> ok(mod, 0);
        mpz_t z; mpz_init(z);
        for (unsigned long x = 0; x < mod; ++x) {
            mpz_set_ui(z, x);
            if (kummer_ok_direct(z, k, p)) ok[x] = 1;
        }
        mpz_clear(z);
        tabs.push_back({p, mod, std::move(ok)});
    }
    std::vector<int> corder(P);
    for (int i = 0; i < P; ++i) corder[i] = i;
    std::sort(corder.begin(), corder.end(), [&](int a, int b) {
        double fa = 0, fb = 0;
        for (auto x : tabs[a].ok) fa += x;
        for (auto x : tabs[b].ok) fb += x;
        return (fa / tabs[a].mod) < (fb / tabs[b].mod);
    });

    std::atomic<int> next_r{r_min};
    std::mutex mtx;
    std::set<std::string> found_lines;

    auto worker = [&]() {
        mpz_t n; mpz_init(n);
        while (true) {
            int r = next_r.fetch_add(1);
            if (r > r_max) break;
            auto t0 = std::chrono::steady_clock::now();
            int Mr = std::max(r, k - 1 - r);
            std::vector<std::vector<unsigned long>> allowed_pows(P);
            uint64_t total_cands = 1;
            for (int i = 0; i < P; ++i) {
                int p = ps[i];
                int vk = vp_fact(k, p);
                std::vector<int> vd;
                int vsum = 0;
                for (int j = 0; j < k; ++j) {
                    if (j == r) continue;
                    int v = vp_i(std::abs(r - j), p);
                    vd.push_back(v);
                    vsum += v;
                }
                for (int e = 0; e < (int)ppow[i].size(); ++e) {
                    unsigned long pw = ppow[i][e];
                    bool ok = false;
                    if (e == 0) ok = true;
                    else if (pw > (unsigned long)Mr) ok = (e + vsum == vk);
                    else {
                        int mv = e;
                        for (int v : vd) mv += std::min(v, e);
                        ok = (mv <= vk);
                    }
                    if (ok) allowed_pows[i].push_back(pw);
                }
                total_cands *= allowed_pows[i].size();
            }
            // Direct DFS checking top-3 sparsest Kummer primes at leaf
            std::vector<std::string> local_hits;
            auto dfs = [&](auto& self, int idx, const mpz_t cur) -> void {
                if (idx == P) {
                    for (int ci : corder) {
                        unsigned long nr = (mpz_fdiv_ui(cur, tabs[ci].mod) + (unsigned long)r) % tabs[ci].mod;
                        if (!tabs[ci].ok[nr]) return;
                    }
                    mpz_add_ui(n, cur, (unsigned long)r);
                    if (mpz_cmp_ui(n, (unsigned long)(2 * k)) >= 0) {
                        if (!good_direct_legendre(n, k, ps)) {
                            fprintf(stderr, "FATAL: direct Legendre mismatch at k=%d r=%d\n", k, r);
                            exit(2);
                        }
                        int d = deficiency_direct(n, k, ps);
                        local_hits.push_back(std::to_string(k) + "," + mpz_to_str(n) + "," + std::to_string(d) + ",r=" + std::to_string(r));
                    }
                    return;
                }
                mpz_t nxt; mpz_init(nxt);
                for (unsigned long pw : allowed_pows[idx]) {
                    mpz_mul_ui(nxt, cur, pw);
                    self(self, idx + 1, nxt);
                }
                mpz_clear(nxt);
            };
            mpz_t one; mpz_init_set_ui(one, 1);
            dfs(dfs, 0, one);
            mpz_clear(one);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            {
                std::lock_guard<std::mutex> lk(mtx);
                for (auto& s : local_hits) found_lines.insert(s);
                if (!local_hits.empty() || dt > 1.0) {
                    printf("[AUDIT-B] k=%d r=%d | cands=%llu | %.3fs | hits=%zu\n",
                           k, r, (unsigned long long)total_cands, dt, local_hits.size());
                    fflush(stdout);
                }
            }
        }
        mpz_clear(n);
    };
    int nt = std::min(threads, r_max - r_min + 1);
    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    printf("[AUDIT-B SUMMARY] k=%d r=[%d..%d] | total_unique_hits=%zu\n", k, r_min, r_max, found_lines.size());
    for (const auto& s : found_lines) printf("  HIT %s\n", s.c_str());
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage:\n  %s A <k_min> <k_max> [threads=16] [out_csv]\n  %s B <k> <r_min> <r_max> [threads=16]\n", argv[0], argv[0]);
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "A") {
        int k_min = atoi(argv[2]), k_max = atoi(argv[3]);
        int threads = (argc >= 5) ? atoi(argv[4]) : 16;
        std::string out_csv = (argc >= 6) ? argv[5] : "";
        return run_mode_A(k_min, k_max, threads, out_csv);
    } else if (mode == "B") {
        int k = atoi(argv[2]), r_min = atoi(argv[3]), r_max = atoi(argv[4]);
        int threads = (argc >= 6) ? atoi(argv[5]) : 16;
        return run_mode_B(k, r_min, r_max, threads);
    }
    fprintf(stderr, "Unknown mode: %s\n", mode.c_str());
    return 1;
}
