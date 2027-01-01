#pragma STDC FENV_ACCESS ON

#include "cr_mesh.hpp"
#include "goerisch.hpp"
#include "ival.hpp"
#include "ldlt.hpp"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace fver;

struct ClaimEntry {
    std::string kind;
    Ival v1 = Ival::zero();
    Ival v2 = Ival::zero();
    int64_t i1 = 0;
    int64_t i2 = 0;
};

int64_t parse_exact_int64(const std::string& s) {
    if (s.empty()) throw std::runtime_error("Empty integer claim");
    size_t pos = 0;
    bool neg = false;
    if (s[pos] == '-') { neg = true; ++pos; }
    else if (s[pos] == '+') { ++pos; }
    if (pos >= s.size()) throw std::runtime_error("Sign-only integer claim: " + s);
    uint64_t acc = 0;
    for (; pos < s.size(); ++pos) {
        char ch = s[pos];
        if (ch < '0' || ch > '9') {
            throw std::runtime_error("Invalid character in integer claim: " + s);
        }
        if (acc > 900000000000000000ULL) {
            throw std::runtime_error("Integer claim overflow: " + s);
        }
        acc = acc * 10ULL + static_cast<uint64_t>(ch - '0');
    }
    return neg ? -static_cast<int64_t>(acc) : static_cast<int64_t>(acc);
}

Ival parse_decimal_ival(const std::string& s) {
    if (s.empty()) throw std::runtime_error("Empty decimal claim");
    size_t pos = 0;
    bool neg = false;
    if (s[pos] == '-') { neg = true; ++pos; }
    else if (s[pos] == '+') { ++pos; }
    int64_t num = 0;
    int64_t den = 1;
    bool seen_dot = false;
    bool seen_digit = false;
    for (; pos < s.size(); ++pos) {
        char ch = s[pos];
        if (ch == '.') {
            if (seen_dot) throw std::runtime_error("Multiple dots in decimal claim: " + s);
            seen_dot = true;
        } else if (ch >= '0' && ch <= '9') {
            seen_digit = true;
            if (num > 900000000000000000LL || (seen_dot && den > 100000000000000000LL)) {
                throw std::runtime_error("Decimal claim precision overflow: " + s);
            }
            num = num * 10LL + static_cast<int64_t>(ch - '0');
            if (seen_dot) den *= 10LL;
        } else {
            throw std::runtime_error("Invalid character in decimal claim: " + s);
        }
    }
    if (!seen_digit) throw std::runtime_error("No digits in decimal claim: " + s);
    return from_ratio(neg ? -num : num, den);
}

const std::unordered_set<std::string>& canonical_claim_keys() {
    static const std::unordered_set<std::string> keys = {
        "2d_sym_L2_n16_s10",
        "2d_odd_L2_n16_s10",
        "lbend_2d_lambda_star",
        "thma_triv_R2_d05_n12_s103",
        "thma_odd_R2_d05_n12_s103",
        "nc_triv_R2_d05_n12_s90",
        "nc_triv_R2_d05_n12_s115",
        "nc_odd_R2_d05_n12_s104",
        "thma_triv_R25_d05_n12_s41_40",
        "thma_odd_R25_d05_n12_s41_40",
        "nc_triv_R25_d05_n12_s90",
        "nc_triv_R25_d05_n12_s116",
        "nc_odd_R25_d05_n12_s104",
        "thmb_3d_lambda_1",
        "cross_2d_nn_L2_n16_s10",
        "cross_2d_dn_L2_n16_s10",
        "cross_2d_lambda_star",
        "cross_thma_nnn_triv_R2_d05_n10_s103",
        "cross_thma_nnn_odd_R2_d05_n10_s103",
        "cross_thma_dnn_R2_d05_n10_s103",
        "cross_thma_ddn_R2_d05_n10_s103",
        "cross_thma_ddd_R2_d05_n10_s103",
        "cross_nc_nnn_triv_R2_d05_n10_s70",
        "cross_nc_nnn_triv_R2_d05_n10_s138",
        "cross_nc_nnn_odd_R2_d05_n10_s120",
        "cross_nc_dnn_R2_d05_n10_s115",
        "cross_thma_nnn_triv_R25_d05_n10_s41_40",
        "cross_thma_nnn_odd_R25_d05_n10_s41_40",
        "cross_thma_dnn_R25_d05_n10_s41_40",
        "cross_thma_ddn_R25_d05_n10_s41_40",
        "cross_thma_ddd_R25_d05_n10_s41_40",
        "cross_nc_nnn_triv_R25_d05_n10_s70",
        "cross_nc_nnn_triv_R25_d05_n10_s120",
        "cross_nc_nnn_odd_R25_d05_n10_s110",
        "cross_nc_dnn_R25_d05_n10_s110",
        "cross_3d_lambda_1",
        "binding_gap_ratio",
    };
    return keys;
}

std::unordered_map<std::string, ClaimEntry> load_claims(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open claims file: " + path);
    const auto& allowed = canonical_claim_keys();
    std::unordered_map<std::string, ClaimEntry> m;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string key, kind, s1, s2, extra;
        if (!(iss >> key >> kind >> s1 >> s2) || (iss >> extra)) {
            throw std::runtime_error("Malformed line in claims file: " + line);
        }
        if (m.find(key) != m.end()) {
            throw std::runtime_error("Duplicate claim key: " + key);
        }
        if (allowed.find(key) == allowed.end()) {
            throw std::runtime_error("Unknown claim key: " + key);
        }
        ClaimEntry e;
        e.kind = kind;
        if (kind == "interval") {
            e.v1 = parse_decimal_ival(s1);
            e.v2 = parse_decimal_ival(s2);
            if (!e.v1.is_finite() || !e.v2.is_finite() || !(e.v1.hi <= e.v2.lo())) {
                throw std::runtime_error("Invalid interval claim: " + key);
            }
        } else if (kind == "inertia") {
            e.i1 = parse_exact_int64(s1);
            e.i2 = parse_exact_int64(s2);
        } else {
            throw std::runtime_error("Unknown claim kind: " + kind);
        }
        m.emplace(key, e);
    }
    if (m.size() != allowed.size()) {
        throw std::runtime_error("Claims file missing required canonical keys");
    }
    return m;
}

// Certified outward-directed 12-decimal formatting computed under active FE_UPWARD.
std::string fmt_outward_12(double x, bool round_up) {
    if (!std::isfinite(x) || x < 0.0 || x > 1000.0) {
        throw std::runtime_error("Out-of-range value for outward 12-decimal formatting");
    }
    constexpr int64_t SCALE = 1000000000000LL;
    Ival scaled = imul(Ival::from_double_exact(x), Ival::from_int64(SCALE));
    int64_t q = round_up ? static_cast<int64_t>(std::ceil(scaled.hi))
                         : static_cast<int64_t>(std::floor(scaled.lo()));
    if (round_up) {
        while (!(from_ratio(q, SCALE).lo() >= x)) ++q;
    } else {
        while (!(from_ratio(q, SCALE).hi <= x)) --q;
    }
    if (q < 0) q = 0;
    int64_t whole = q / SCALE;
    int64_t frac = q % SCALE;
    char buf[64];
    std::snprintf(buf, sizeof(buf), "%lld.%012lld", (long long)whole, (long long)frac);
    return std::string(buf);
}

std::string fmt_outward_10(double x, bool round_up) {
    if (!std::isfinite(x) || x < 0.0 || x > 1000.0) {
        throw std::runtime_error("Out-of-range value for outward 10-decimal formatting");
    }
    constexpr int64_t SCALE = 10000000000LL;
    Ival scaled = imul(Ival::from_double_exact(x), Ival::from_int64(SCALE));
    int64_t q = round_up ? static_cast<int64_t>(std::ceil(scaled.hi))
                         : static_cast<int64_t>(std::floor(scaled.lo()));
    if (round_up) {
        while (!(from_ratio(q, SCALE).lo() >= x)) ++q;
    } else {
        while (!(from_ratio(q, SCALE).hi <= x)) --q;
    }
    if (q < 0) q = 0;
    int64_t whole = q / SCALE;
    int64_t frac = q % SCALE;
    char buf[64];
    std::snprintf(buf, sizeof(buf), "%lld.%010lld", (long long)whole, (long long)frac);
    return std::string(buf);
}

std::string fmt_outward_8(double x, bool round_up) {
    if (!std::isfinite(x) || x < 0.0 || x > 1000.0) {
        throw std::runtime_error("Out-of-range value for outward 8-decimal formatting");
    }
    constexpr int64_t SCALE = 100000000LL;
    Ival scaled = imul(Ival::from_double_exact(x), Ival::from_int64(SCALE));
    int64_t q = round_up ? static_cast<int64_t>(std::ceil(scaled.hi))
                         : static_cast<int64_t>(std::floor(scaled.lo()));
    if (round_up) {
        while (!(from_ratio(q, SCALE).lo() >= x)) ++q;
    } else {
        while (!(from_ratio(q, SCALE).hi <= x)) --q;
    }
    if (q < 0) q = 0;
    int64_t whole = q / SCALE;
    int64_t frac = q % SCALE;
    char buf[64];
    std::snprintf(buf, sizeof(buf), "%lld.%08lld", (long long)whole, (long long)frac);
    return std::string(buf);
}

static Ival pow10_ival(int k) {
    if (k == 0) return Ival::from_int64(1);
    int ak = (k < 0) ? -k : k;
    Ival p = Ival::from_int64(1);
    Ival ten = Ival::from_int64(10);
    for (int i = 0; i < ak; ++i) p = imul(p, ten);
    return (k < 0) ? irecip(p) : p;
}

// Certified outward-directed scientific formatting computed under active FE_UPWARD.
std::string fmt_outward_sci(double x, int digits, bool round_up) {
    if (!std::isfinite(x) || x < 0.0 || digits < 1 || digits > 12) {
        throw std::runtime_error("Invalid input for outward scientific formatting");
    }
    if (x == 0.0) {
        return std::string("0.") + std::string(static_cast<size_t>(digits), '0') + "e+00";
    }
    int64_t ten_d = 1;
    for (int i = 0; i < digits; ++i) ten_d *= 10;
    int64_t ten_d1 = ten_d * 10;
    int e = static_cast<int>(std::floor(std::log10(x)));
    while (pow10_ival(e + 1).hi <= x) ++e;
    while (pow10_ival(e).lo() > x) --e;
    Ival scaled = imul(Ival::from_double_exact(x), pow10_ival(digits - e));
    int64_t q = round_up ? static_cast<int64_t>(std::ceil(scaled.hi))
                         : static_cast<int64_t>(std::floor(scaled.lo()));
    while (q >= ten_d1) {
        q = round_up ? (q + 9) / 10 : q / 10;
        ++e;
    }
    while (q < ten_d) {
        q *= 10;
        --e;
    }
    auto repr_ival = [&](int64_t qq, int ee) -> Ival {
        return imul(Ival::from_int64(qq), pow10_ival(ee - digits));
    };
    if (round_up) {
        while (!(repr_ival(q, e).lo() >= x)) {
            ++q;
            if (q >= ten_d1) { q = ten_d; ++e; }
        }
    } else {
        while (!(repr_ival(q, e).hi <= x)) {
            --q;
            if (q < ten_d) { q = ten_d1 - 1; --e; }
        }
    }
    int64_t lead = q / ten_d;
    int64_t frac = q % ten_d;
    char buf[64];
    std::snprintf(buf, sizeof(buf), "%lld.%0*lld%c%+03d",
                  (long long)lead, digits, (long long)frac, 'e', e);
    return std::string(buf);
}

bool check_interval_claim(const std::unordered_map<std::string, ClaimEntry>& claims,
                          std::unordered_set<std::string>& verified_keys,
                          const std::string& key, double cert_lo, double cert_hi) {
    auto it = claims.find(key);
    if (it == claims.end() || it->second.kind != "interval") return false;
    bool ok = (it->second.v1.hi <= cert_lo) && (cert_hi <= it->second.v2.lo());
    if (ok) verified_keys.insert(key);
    return ok;
}

bool check_inertia_claim(const std::unordered_map<std::string, ClaimEntry>& claims,
                         std::unordered_set<std::string>& verified_keys,
                         const std::string& key, int64_t n_neg, int64_t n_ambig) {
    auto it = claims.find(key);
    if (it == claims.end() || it->second.kind != "inertia") return false;
    bool ok = (n_neg == it->second.i1) && (n_ambig == it->second.i2);
    if (ok) verified_keys.insert(key);
    return ok;
}

// Pure FE_UPWARD analytic chain for 3D Theorem A (Layer or Cross) using pinned exact rational tuples
// shared identically across Verifier A, Verifier B, Lean 4, and paper/main.tex.
struct Analytic3D {
    int64_t denom = 10000000LL;
    int64_t a_out_num = 10000000LL;
    int64_t a_strip_num = 0;
    int64_t m_out_num = 0;
    int64_t m_strip_num = 0;
    int64_t a1_num = 0;
    int64_t a2_num = 0;
    Ival alpha_cert = Ival::zero();
    Ival strip_margin = Ival::zero();
    Ival eps = Ival::zero();
    Ival proj_slack = Ival::zero();
    bool ok = false;
};

Analytic3D certify_3d_analytic_chain(
    Ival lam_star_hi_in,
    int64_t m_out_num_pinned,
    int R_num, int R_den,
    int d_num, int d_den,
    int n_grid,
    int64_t a1_num_pinned,
    int64_t a2_num_pinned,
    int64_t theta_num, // out of D = 10^7
    int64_t mu_num,    // out of D = 10^7
    int64_t p_cert, int64_t q_cert,
    bool is_cross
) {
    Analytic3D out;
    const int64_t D = out.denom;
    // Fail-closed verify that the pinned rational upper threshold exceeds self-certified lam_star_hi!
    Ival lam_hi = from_ratio(m_out_num_pinned, D);
    if (!(lam_hi.lo() >= lam_star_hi_in.hi)) return out;

    out.m_out_num = m_out_num_pinned;
    out.a1_num = a1_num_pinned;
    out.a2_num = a2_num_pinned;
    out.a_strip_num = D - theta_num;
    out.m_strip_num = m_out_num_pinned + mu_num;

    Ival pi = pi_ival();
    Ival pi2 = isqr(pi);
    Ival R_iv = from_ratio(R_num, R_den);
    Ival d_iv = from_ratio(d_num, d_den);
    Ival n_iv = Ival::from_int64(n_grid);
    Ival theta = from_ratio(theta_num, D);
    Ival mu = from_ratio(mu_num, D);

    // 1. Tail Riccati 2-term + denominator supersolution with pinned (a1, a2)
    Ival gap = isub(pi2, lam_hi);
    if (!gap.strictly_pos()) return out;
    Ival gamma = isqrt(gap);

    Ival arm_len = is_cross ? isub(R_iv, from_ratio(1, 2)) : R_iv;
    if (!arm_len.strictly_pos()) return out;
    Ival C_core = is_cross ? lam_hi : isub(lam_hi, idiv(pi2, Ival::from_int64(2)));
    if (!C_core.strictly_pos()) return out;

    Ival e0 = iexp_neg(imul(imul(Ival::from_int64(2), gamma), arm_len));
    Ival c_R = imul(imul(Ival::from_int64(2), C_core), e0);
    Ival d_R = idiv(imul(c_R, e0), iadd(Ival::one(), e0));

    Ival a1_c = from_ratio(a1_num_pinned, D);
    Ival a2_c = from_ratio(a2_num_pinned, D);
    Ival c1 = isub(imul(imul(Ival::from_int64(2), gamma), a1_c), c_R);
    Ival c2 = isub(iadd(imul(imul(Ival::from_int64(4), gamma), a2_c), d_R), isqr(iadd(a1_c, a2_c)));
    if (!c1.strictly_pos() || !c2.strictly_pos()) return out;
    Ival alpha_c = iadd(a1_c, a2_c);

    // 2. Strip Riccati volume conversion: sqrt(theta*mu)*tanh(delta*sqrt(mu/theta)) > alpha_c
    Ival beta = isqrt(idiv(mu, theta));
    Ival strip_lhs = imul(isqrt(imul(theta, mu)), itanh(imul(beta, d_iv)));
    Ival s_margin = isub(strip_lhs, alpha_c);
    if (!s_margin.strictly_pos()) return out;

    // 3. H^1-only 3D Kuhn CR projection gate: 1/s_cert + eps < 1
    Ival kappa_sq = iadd(idiv(Ival::from_int64(3), pi2), from_ratio(1, 72));
    Ival max_ratio = idiv(iadd(lam_hi, mu), isub(Ival::one(), theta));
    Ival eps = imul(idiv(kappa_sq, isqr(n_iv)), max_ratio);
    Ival inv_s = from_ratio(p_cert, q_cert);
    Ival slack = isub(Ival::one(), iadd(inv_s, eps));
    if (!slack.strictly_pos()) return out;

    out.alpha_cert = alpha_c;
    out.strip_margin = s_margin;
    out.eps = eps;
    out.proj_slack = slack;
    out.ok = true;
    return out;
}

// Pure FE_UPWARD independent verification of the analytic 1-scalar-trace proof
// (Layer unperturbed, Cross critical B=8, Layer critical B=8, Layer self-certified-bound B=8,
//  plus finite-truncation coercivity at T=3 Layer and T=6 Cross).
struct OneTraceRowResult {
    bool ok = false;
    Ival P_val = Ival::zero();
    Ival trace_gain = Ival::zero();
    Ival H0 = Ival::zero();
    Ival J = Ival::zero();
    Ival near_prism_margin = Ival::zero();
    Ival cross_odd_margin = Ival::zero();
};

OneTraceRowResult verify_one_trace_row(
    bool is_cross_neumann,
    int64_t g_num, int64_t g_den,
    int64_t a_num, int64_t a_den,
    int64_t B_int,
    const std::vector<int64_t>& b_nums, int64_t b_den,
    bool use_external_mu_hi, Ival external_mu_hi
) {
    OneTraceRowResult out;
    Ival pi = pi_ival();
    Ival pi2 = isqr(pi);
    Ival sqrt2 = isqrt(Ival::from_int64(2));
    Ival g = from_ratio(g_num, g_den);
    Ival a = from_ratio(a_num, a_den);
    Ival B = Ival::from_int64(B_int);

    Ival p1 = is_cross_neumann ? idiv(pi, Ival::from_int64(2)) : pi;
    Ival L = isub(isqr(p1), isqr(g));
    if (!L.strictly_pos()) return out;

    if (use_external_mu_hi) {
        if (!isub(L, external_mu_hi).strictly_pos()) return out;
        out.P_val = isub(external_mu_hi, L);
    } else {
        const size_t M = b_nums.size();
        std::vector<Ival> bv(M), pv(M), gv(M), dv_sign(M);
        Ival diag_sum = Ival::zero();
        for (size_t idx = 0; idx < M; ++idx) {
            int64_t i = static_cast<int64_t>(idx) + 1;
            bv[idx] = from_ratio(b_nums[idx], b_den);
            pv[idx] = is_cross_neumann ? imul(from_ratio(2 * i - 1, 2), pi)
                                       : imul(Ival::from_int64(i), pi);
            Ival diff = isub(isqr(pv[idx]), L);
            if (!diff.strictly_pos()) return out;
            gv[idx] = isqrt(diff);
            Ival hprime = is_cross_neumann ? imul(gv[idx], itanh(gv[idx]))
                                           : imul(gv[idx], icoth(gv[idx]));
            diag_sum = iadd(diag_sum, imul(isqr(bv[idx]), iadd(gv[idx], hprime)));
            // d_i = sqrt(2) * p_i * (-1)^i for D, and -sqrt(2) * p_i * (-1)^{i-1} = sqrt(2) * p_i * (-1)^i for N!
            // Both have d_i * d_j = 2 * p_i * p_j * (-1)^{i+j}.
            dv_sign[idx] = ((i & 1) == 0) ? pv[idx] : ineg(pv[idx]);
        }
        Ival dbl_sum = Ival::zero();
        for (size_t i = 0; i < M; ++i) {
            for (size_t j = 0; j < M; ++j) {
                Ival num = imul(Ival::from_int64(2), imul(imul(bv[i], bv[j]), imul(dv_sign[i], dv_sign[j])));
                Ival den = isub(iadd(isqr(pv[i]), isqr(pv[j])), L);
                if (!den.strictly_pos()) return out;
                dbl_sum = iadd(dbl_sum, idiv(num, den));
            }
        }
        out.P_val = isub(diag_sum, dbl_sum);
        if (!out.P_val.strictly_neg()) return out;
    }

    Ival nu = is_cross_neumann ? Ival::zero() : idiv(pi2, Ival::from_int64(2));
    Ival nu_prime = is_cross_neumann ? pi2 : imul(from_ratio(5, 2), pi2);
    Ival C = isub(L, nu);
    Ival delta = isub(nu_prime, L);
    Ival m_mass = from_ratio(1, 20);
    Ival k = isqrt(iadd(C, m_mass));
    Ival ka = imul(k, a);
    Ival half_pi = idiv(pi, Ival::from_int64(2));
    if (!C.strictly_pos() || !isub(p1, k).strictly_pos() || !isub(half_pi, ka).strictly_pos()) return out;

    Ival D0 = is_cross_neumann ? ineg(imul(k, itan_small(k))) : imul(k, icot_small(k));
    Ival A = imul(k, icot_small(ka));
    out.trace_gain = iadd(A, idiv(D0, Ival::from_int64(3)));
    if (!out.trace_gain.strictly_pos()) return out;

    Ival W0 = irecip(imul(Ival::from_int64(4), isqr(B)));
    Ival b0 = irecip(imul(Ival::from_int64(2), iadd(B, a)));
    if (!isub(m_mass, W0).strictly_pos()) return out;
    Ival near_orth = isub(delta, iadd(W0, imul(b0, iadd(irecip(a), Ival::one()))));
    Ival near_prism = isub(isqr(g), iadd(W0, imul(b0, iadd(idiv(Ival::from_int64(2), a), sqrt2))));
    Ival near_grad = isub(Ival::one(), imul(sqrt2, b0));
    if (!near_orth.strictly_pos() || !near_prism.strictly_pos() || !near_grad.strictly_pos()) return out;
    out.near_prism_margin = near_prism;

    Ival rho = idiv(b0, g);
    Ival ga = imul(g, a);
    if (!isub(itanh(ga), rho).strictly_pos()) return out;

    Ival H0 = idiv(imul(C, iexp_neg(imul(Ival::from_int64(2), ga))),
                   imul(imul(Ival::from_int64(2), sqrt2), isqr(g)));
    Ival one_minus_rho = isub(Ival::one(), rho);
    if (!one_minus_rho.strictly_pos()) return out;
    Ival J = imul(H0, idiv(iadd(Ival::one(), rho), imul(isqr(one_minus_rho), one_minus_rho)));
    if (!isub(Ival::one(), J).strictly_pos()) return out;
    out.H0 = H0;
    out.J = J;

    if (is_cross_neumann) {
        Ival odd_m = isub(isub(Ival::one(), idiv(iadd(L, W0), isqr(p1))),
                          irecip(imul(Ival::from_int64(2), B)));
        if (!odd_m.strictly_pos()) return out;
        out.cross_odd_margin = odd_m;
    }

    out.ok = true;
    return out;
}

struct CoreStabilityResult {
    bool ok = false;
    Ival coeff = Ival::zero();
    Ival lam2_N = Ival::zero();
};

CoreStabilityResult certify_localized_core_stability(const Analytic3D& an3) {
    CoreStabilityResult out;
    Ival pi = pi_ival();
    Ival pi2 = isqr(pi);
    Ival D = Ival::from_int64(an3.denom);
    Ival lam_hi = idiv(Ival::from_int64(an3.m_out_num), D);
    Ival theta = idiv(Ival::from_int64(an3.denom - an3.a_strip_num), D);
    Ival mu = idiv(Ival::from_int64(an3.m_strip_num - an3.m_out_num), D);
    // Sorting-based Kuhn simplex reflection into [0,h]^3 reduces 3/pi^2 to 1/pi^2:
    Ival kappa_refl_sq = iadd(irecip(pi2), from_ratio(1, 72));
    Ival eps_refl = imul(idiv(kappa_refl_sq, Ival::from_int64(144)),
                         idiv(iadd(lam_hi, mu), isub(Ival::one(), theta)));
    Ival b = isub(Ival::one(), iadd(from_ratio(100, 103), eps_refl));
    if (!b.strictly_pos() || !isub(Ival::one(), b).strictly_pos()) return out;
    out.coeff = imul(idiv(b, isub(Ival::one(), b)), lam_hi);
    out.lam2_N = iadd(lam_hi, out.coeff);
    out.ok = (out.coeff.lo() > 0.194521366308) && (out.lam2_N.lo() > 9.364573966308);
    return out;
}

bool check_ldlt_ok(const LdltResult& r,
                   const std::unordered_map<std::string, ClaimEntry>& claims,
                   std::unordered_set<std::string>& verified_keys,
                   const std::string& key,
                   int64_t expected_neg) {
    return r.fe_upward_ok && r.finite_ok && r.n_ambig == 0 && r.n_neg == expected_neg
        && check_inertia_claim(claims, verified_keys, key, r.n_neg, r.n_ambig);
}

double get_peak_rss_mb() {
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        return static_cast<double>(ru.ru_maxrss) / (1024.0 * 1024.0);
    }
    return -1.0;
}

} // namespace

int main(int argc, char** argv) {
    bool quick_mode = false;
    bool show_timing = false;
    std::string base_dir = ".";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--quick") quick_mode = true;
        else if (arg == "--timing") show_timing = true;
        else if (arg == "--dir" && i + 1 < argc) base_dir = argv[++i];
        else {
            std::fprintf(stderr, "Usage: %s [--quick] [--timing] [--dir <base_dir>]\n", argv[0]);
            return 2;
        }
    }

    auto t0 = std::chrono::steady_clock::now();

    if (!verify_fe_upward()) {
        std::fprintf(stderr, "FATAL: Hardware FE_UPWARD self-test failed.\n");
        return 3;
    }

    const std::string claims_path = base_dir + "/data/claims.tsv";
    const std::string lbend_path = base_dir + "/witness/lbend_2d.bin";
    const std::string thmb_path = base_dir + "/witness/thmb_3d.bin";
    const std::string cross2d_path = base_dir + "/witness/cross_2d.bin";
    const std::string cross3d_path = base_dir + "/witness/cross_3d.bin";

    bool all_ok = true;

    try {
        const auto claims = load_claims(claims_path);
        std::unordered_set<std::string> verified_keys;
        const Ref2D ref2d = build_ref_2d_exact();
        const Ref3D ref3d = build_ref_3d_exact();

        // =====================================================================
        // PART I: 3D FICHERA LAYER (Unit-Width)
        // =====================================================================

        // 1. 2D L-bend Uniqueness below pi^2 (L=2, n=16, s=10/1)
        Ival pi = pi_ival();
        Ival pi2 = isqr(pi);
        Ival kappa2d_sq = iadd(idiv(Ival::from_int64(2), pi2), from_ratio(1, 36));
        Ival gate_2d_lhs = iadd(from_ratio(1, 10), idiv(kappa2d_sq, Ival::from_int64(16 * 16)));
        Ival gate_2d_slack = isub(irecip(pi2), gate_2d_lhs);
        if (!gate_2d_slack.strictly_pos() || !(gate_2d_slack.lo() >= 4.2110495e-4)) {
            std::fprintf(stderr, "FATAL: 2D CR projection gate failed.\n");
            return 4;
        }

        auto m2_sym = assemble_2d_cr(2, 16, false);
        auto p2_sym = prepare_pencil(m2_sym);
        auto r2_sym = factorize_ldlt_upward(p2_sym, 1, 10);

        auto m2_odd = assemble_2d_cr(2, 16, true);
        auto p2_odd = prepare_pencil(m2_odd);
        auto r2_odd = factorize_ldlt_upward(p2_odd, 1, 10);

        all_ok = all_ok
              && check_ldlt_ok(r2_sym, claims, verified_keys, "2d_sym_L2_n16_s10", 1)
              && check_ldlt_ok(r2_odd, claims, verified_keys, "2d_odd_L2_n16_s10", 0);

        // 2. 2D L-bend Goerisch-Temple Enclosure (self-certified lambda_*)
        auto lbend = verify_lbend_2d(lbend_path, &ref2d);
        all_ok = all_ok && check_interval_claim(claims, verified_keys, "lbend_2d_lambda_star", lbend.lam_lo.lo(), lbend.lam_hi.hi);

        // 3. 3D Layer Analytic Chain for primary geometry (R=2.0, delta=0.5, n=12, s=103/100)
        //    using pinned unified rational tuple shared with Verifier B, Lean 4, and paper
        auto an3 = certify_3d_analytic_chain(
            lbend.lam_hi, 91700526LL, 2, 1, 1, 2, 12,
            1784475LL, 72733LL,
            508000LL, 7413000LL, 100LL, 103LL, false
        );
        auto an3_r25 = certify_3d_analytic_chain(
            lbend.lam_hi, 91700526LL, 5, 2, 1, 2, 12,
            773180LL, 12650LL,
            221000LL, 3082000LL, 40LL, 41LL, false
        );
        if (!an3.ok || !an3_r25.ok) {
            std::fprintf(stderr, "FATAL: 3D Layer analytic chain certification failed.\n");
            return 5;
        }
        auto core_stab = certify_localized_core_stability(an3);
        if (!core_stab.ok) {
            std::fprintf(stderr, "FATAL: Localized Layer core stability certification failed.\n");
            return 5;
        }

        // 4. 3D Layer Theorem A on primary geometry (R=2.0, delta=0.5, n=12)
        auto m3_triv = assemble_3d_cr(24, 18, 12, an3.a_out_num, an3.a_strip_num, an3.m_out_num, an3.m_strip_num, false);
        auto p3_triv = prepare_pencil(m3_triv);
        auto r3_triv = factorize_ldlt_upward(p3_triv, 100, 103);
        all_ok = all_ok && check_ldlt_ok(r3_triv, claims, verified_keys, "thma_triv_R2_d05_n12_s103", 1);

        LdltResult nc_triv_90, nc_triv_115, r3_odd, nc_odd_104;
        LdltResult r3_triv25, nc_triv25_90, nc_triv25_116, r3_odd25, nc_odd25_104;
        if (!quick_mode) {
            nc_triv_90 = factorize_ldlt_upward(p3_triv, 100, 90);
            nc_triv_115 = factorize_ldlt_upward(p3_triv, 100, 115);
            all_ok = all_ok
                  && check_ldlt_ok(nc_triv_90, claims, verified_keys, "nc_triv_R2_d05_n12_s90", 0)
                  && check_ldlt_ok(nc_triv_115, claims, verified_keys, "nc_triv_R2_d05_n12_s115", 2);

            auto m3_odd = assemble_3d_cr(24, 18, 12, an3.a_out_num, an3.a_strip_num, an3.m_out_num, an3.m_strip_num, true);
            auto p3_odd = prepare_pencil(m3_odd);
            r3_odd = factorize_ldlt_upward(p3_odd, 100, 103);
            nc_odd_104 = factorize_ldlt_upward(p3_odd, 100, 104);
            all_ok = all_ok
                  && check_ldlt_ok(r3_odd, claims, verified_keys, "thma_odd_R2_d05_n12_s103", 0)
                  && check_ldlt_ok(nc_odd_104, claims, verified_keys, "nc_odd_R2_d05_n12_s104", 1);

            // Secondary 3D Layer geometry (R=2.5, delta=0.5, n=12, s=41/40) + 3 negative controls
            auto m3_triv25 = assemble_3d_cr(30, 24, 12, an3_r25.a_out_num, an3_r25.a_strip_num, an3_r25.m_out_num, an3_r25.m_strip_num, false);
            auto p3_triv25 = prepare_pencil(m3_triv25);
            r3_triv25 = factorize_ldlt_upward(p3_triv25, 40, 41);
            nc_triv25_90 = factorize_ldlt_upward(p3_triv25, 100, 90);
            nc_triv25_116 = factorize_ldlt_upward(p3_triv25, 100, 116);
            all_ok = all_ok
                  && check_ldlt_ok(r3_triv25, claims, verified_keys, "thma_triv_R25_d05_n12_s41_40", 1)
                  && check_ldlt_ok(nc_triv25_90, claims, verified_keys, "nc_triv_R25_d05_n12_s90", 0)
                  && check_ldlt_ok(nc_triv25_116, claims, verified_keys, "nc_triv_R25_d05_n12_s116", 2);

            auto m3_odd25 = assemble_3d_cr(30, 24, 12, an3_r25.a_out_num, an3_r25.a_strip_num, an3_r25.m_out_num, an3_r25.m_strip_num, true);
            auto p3_odd25 = prepare_pencil(m3_odd25);
            r3_odd25 = factorize_ldlt_upward(p3_odd25, 40, 41);
            nc_odd25_104 = factorize_ldlt_upward(p3_odd25, 100, 104);
            all_ok = all_ok
                  && check_ldlt_ok(r3_odd25, claims, verified_keys, "thma_odd_R25_d05_n12_s41_40", 0)
                  && check_ldlt_ok(nc_odd25_104, claims, verified_keys, "nc_odd_R25_d05_n12_s104", 1);
        }

        // 5. 3D Layer Theorem B Goerisch-Temple Enclosure using canonical claims.tsv planar rho
        const Ival rho_layer_canon = claims.at("lbend_2d_lambda_star").v1;
        all_ok = all_ok && (rho_layer_canon.hi <= lbend.lam_lo.lo());
        auto thmb = verify_thmb_3d(thmb_path, rho_layer_canon, &ref3d);
        all_ok = all_ok
              && (thmb.lam_hi.hi < rho_layer_canon.lo())
              && check_interval_claim(claims, verified_keys, "thmb_3d_lambda_1", thmb.lam_lo.lo(), thmb.lam_hi.hi);

        // =====================================================================
        // PART II: 3D FICHERA CROSS (Self-Certified 2D Threshold + Dual-Geom Thm A + Thm B)
        // =====================================================================

        // 6. 2D Cross Uniqueness below pi^2 (Q_{2, L}, L=2, n=16, s=10/1, zero-tail)
        auto mc2_nn = assemble_2d_cross_cr(2, 16, false, false);
        auto pc2_nn = prepare_pencil(mc2_nn);
        auto rc2_nn = factorize_ldlt_upward(pc2_nn, 1, 10);

        auto mc2_dn = assemble_2d_cross_cr(2, 16, true, false);
        auto pc2_dn = prepare_pencil(mc2_dn);
        auto rc2_dn = factorize_ldlt_upward(pc2_dn, 1, 10);

        all_ok = all_ok
              && check_ldlt_ok(rc2_nn, claims, verified_keys, "cross_2d_nn_L2_n16_s10", 1)
              && check_ldlt_ok(rc2_dn, claims, verified_keys, "cross_2d_dn_L2_n16_s10", 0);

        // 7. 2D Cross Goerisch-Temple Enclosure (self-certified lambda_*^cross)
        auto cross2d = verify_cross_2d(cross2d_path, &ref2d);
        all_ok = all_ok && check_interval_claim(claims, verified_keys, "cross_2d_lambda_star", cross2d.lam_lo.lo(), cross2d.lam_hi.hi);

        // 8. 3D Cross Analytic Chains for BOTH Geometries G1 (R=2.0, n=10) & G2 (R=2.5, n=10)
        //    using pinned unified rational tuples & self-certified lambda_*^{cross,hi}!
        auto an_c1 = certify_3d_analytic_chain(
            cross2d.lam_hi, 65100551LL, 2, 1, 1, 2, 10,
            145341LL, 0LL,
            50000LL, 520000LL, 100LL, 103LL, true
        );
        auto an_c2 = certify_3d_analytic_chain(
            cross2d.lam_hi, 65100551LL, 5, 2, 1, 2, 10,
            23249LL, 2LL,
            10000LL, 80000LL, 40LL, 41LL, true
        );
        if (!an_c1.ok || !an_c2.ok) {
            std::fprintf(stderr, "FATAL: 3D Cross analytic chain certification failed.\n");
            return 6;
        }

        // 9. 3D Cross Theorem A — Geometry G1 (R=2.0, delta=0.5, n=10, s=103/100)
        //    NR=20, N_strip=15, n=10; NNN decomposed via S_3 into NNN_triv + NNN_odd
        auto mc1_ntriv = assemble_3d_cross_nnn_s3(20, 15, 10, an_c1.a_out_num, an_c1.a_strip_num, an_c1.m_out_num, an_c1.m_strip_num, false);
        auto pc1_ntriv = prepare_pencil(mc1_ntriv);
        auto rc1_ntriv = factorize_ldlt_upward(pc1_ntriv, 100, 103);
        all_ok = all_ok && check_ldlt_ok(rc1_ntriv, claims, verified_keys, "cross_thma_nnn_triv_R2_d05_n10_s103", 1);

        LdltResult rc1_nc_ntriv_70, rc1_nc_ntriv_138, rc1_nodd, rc1_nc_nodd_120;
        LdltResult rc1_dnn, rc1_nc_dnn_115, rc1_ddn, rc1_ddd;
        if (!quick_mode) {
            rc1_nc_ntriv_70 = factorize_ldlt_upward(pc1_ntriv, 100, 70);
            rc1_nc_ntriv_138 = factorize_ldlt_upward(pc1_ntriv, 100, 138);
            all_ok = all_ok
                  && check_ldlt_ok(rc1_nc_ntriv_70, claims, verified_keys, "cross_nc_nnn_triv_R2_d05_n10_s70", 0)
                  && check_ldlt_ok(rc1_nc_ntriv_138, claims, verified_keys, "cross_nc_nnn_triv_R2_d05_n10_s138", 2);

            auto mc1_nodd = assemble_3d_cross_nnn_s3(20, 15, 10, an_c1.a_out_num, an_c1.a_strip_num, an_c1.m_out_num, an_c1.m_strip_num, true);
            auto pc1_nodd = prepare_pencil(mc1_nodd);
            rc1_nodd = factorize_ldlt_upward(pc1_nodd, 100, 103);
            rc1_nc_nodd_120 = factorize_ldlt_upward(pc1_nodd, 100, 120);
            all_ok = all_ok
                  && check_ldlt_ok(rc1_nodd, claims, verified_keys, "cross_thma_nnn_odd_R2_d05_n10_s103", 0)
                  && check_ldlt_ok(rc1_nc_nodd_120, claims, verified_keys, "cross_nc_nnn_odd_R2_d05_n10_s120", 1);

            auto mc1_dnn = assemble_3d_cross_cr(20, 15, 10, an_c1.a_out_num, an_c1.a_strip_num, an_c1.m_out_num, an_c1.m_strip_num, true, false, false);
            auto pc1_dnn = prepare_pencil(mc1_dnn);
            rc1_dnn = factorize_ldlt_upward(pc1_dnn, 100, 103);
            rc1_nc_dnn_115 = factorize_ldlt_upward(pc1_dnn, 100, 115);
            all_ok = all_ok
                  && check_ldlt_ok(rc1_dnn, claims, verified_keys, "cross_thma_dnn_R2_d05_n10_s103", 0)
                  && check_ldlt_ok(rc1_nc_dnn_115, claims, verified_keys, "cross_nc_dnn_R2_d05_n10_s115", 1);

            auto mc1_ddn = assemble_3d_cross_cr(20, 15, 10, an_c1.a_out_num, an_c1.a_strip_num, an_c1.m_out_num, an_c1.m_strip_num, true, true, false);
            auto pc1_ddn = prepare_pencil(mc1_ddn);
            rc1_ddn = factorize_ldlt_upward(pc1_ddn, 100, 103);
            all_ok = all_ok && check_ldlt_ok(rc1_ddn, claims, verified_keys, "cross_thma_ddn_R2_d05_n10_s103", 0);

            auto mc1_ddd = assemble_3d_cross_cr(20, 15, 10, an_c1.a_out_num, an_c1.a_strip_num, an_c1.m_out_num, an_c1.m_strip_num, true, true, true);
            auto pc1_ddd = prepare_pencil(mc1_ddd);
            rc1_ddd = factorize_ldlt_upward(pc1_ddd, 100, 103);
            all_ok = all_ok && check_ldlt_ok(rc1_ddd, claims, verified_keys, "cross_thma_ddd_R2_d05_n10_s103", 0);
        }

        // 10. 3D Cross Theorem A — Geometry G2 (R=2.5, delta=0.5, n=10, s=41/40)
        //     NR=25, N_strip=20, n=10; NNN decomposed via S_3 into NNN_triv + NNN_odd
        LdltResult rc2_ntriv, rc2_nc_ntriv_70, rc2_nc_ntriv_120, rc2_nodd, rc2_nc_nodd_110;
        LdltResult rc2_dnn, rc2_nc_dnn_110, rc2_ddn, rc2_ddd;
        if (!quick_mode) {
            auto mc2_ntriv = assemble_3d_cross_nnn_s3(25, 20, 10, an_c2.a_out_num, an_c2.a_strip_num, an_c2.m_out_num, an_c2.m_strip_num, false);
            auto pc2_ntriv = prepare_pencil(mc2_ntriv);
            rc2_ntriv = factorize_ldlt_upward(pc2_ntriv, 40, 41);
            rc2_nc_ntriv_70 = factorize_ldlt_upward(pc2_ntriv, 100, 70);
            rc2_nc_ntriv_120 = factorize_ldlt_upward(pc2_ntriv, 100, 120);
            all_ok = all_ok
                  && check_ldlt_ok(rc2_ntriv, claims, verified_keys, "cross_thma_nnn_triv_R25_d05_n10_s41_40", 1)
                  && check_ldlt_ok(rc2_nc_ntriv_70, claims, verified_keys, "cross_nc_nnn_triv_R25_d05_n10_s70", 0)
                  && check_ldlt_ok(rc2_nc_ntriv_120, claims, verified_keys, "cross_nc_nnn_triv_R25_d05_n10_s120", 2);

            auto mc2_nodd = assemble_3d_cross_nnn_s3(25, 20, 10, an_c2.a_out_num, an_c2.a_strip_num, an_c2.m_out_num, an_c2.m_strip_num, true);
            auto pc2_nodd = prepare_pencil(mc2_nodd);
            rc2_nodd = factorize_ldlt_upward(pc2_nodd, 40, 41);
            rc2_nc_nodd_110 = factorize_ldlt_upward(pc2_nodd, 100, 110);
            all_ok = all_ok
                  && check_ldlt_ok(rc2_nodd, claims, verified_keys, "cross_thma_nnn_odd_R25_d05_n10_s41_40", 0)
                  && check_ldlt_ok(rc2_nc_nodd_110, claims, verified_keys, "cross_nc_nnn_odd_R25_d05_n10_s110", 1);

            auto mc2_dnn = assemble_3d_cross_cr(25, 20, 10, an_c2.a_out_num, an_c2.a_strip_num, an_c2.m_out_num, an_c2.m_strip_num, true, false, false);
            auto pc2_dnn = prepare_pencil(mc2_dnn);
            rc2_dnn = factorize_ldlt_upward(pc2_dnn, 40, 41);
            rc2_nc_dnn_110 = factorize_ldlt_upward(pc2_dnn, 100, 110);
            all_ok = all_ok
                  && check_ldlt_ok(rc2_dnn, claims, verified_keys, "cross_thma_dnn_R25_d05_n10_s41_40", 0)
                  && check_ldlt_ok(rc2_nc_dnn_110, claims, verified_keys, "cross_nc_dnn_R25_d05_n10_s110", 1);

            auto mc2_ddn = assemble_3d_cross_cr(25, 20, 10, an_c2.a_out_num, an_c2.a_strip_num, an_c2.m_out_num, an_c2.m_strip_num, true, true, false);
            auto pc2_ddn = prepare_pencil(mc2_ddn);
            rc2_ddn = factorize_ldlt_upward(pc2_ddn, 40, 41);
            all_ok = all_ok && check_ldlt_ok(rc2_ddn, claims, verified_keys, "cross_thma_ddn_R25_d05_n10_s41_40", 0);

            auto mc2_ddd = assemble_3d_cross_cr(25, 20, 10, an_c2.a_out_num, an_c2.a_strip_num, an_c2.m_out_num, an_c2.m_strip_num, true, true, true);
            auto pc2_ddd = prepare_pencil(mc2_ddd);
            rc2_ddd = factorize_ldlt_upward(pc2_ddd, 40, 41);
            all_ok = all_ok && check_ldlt_ok(rc2_ddd, claims, verified_keys, "cross_thma_ddd_R25_d05_n10_s41_40", 0);
        }

        // 11. 3D Cross Theorem B Goerisch-Temple Enclosure using canonical claims.tsv planar rho
        const Ival rho_cross_canon = claims.at("cross_2d_lambda_star").v1;
        all_ok = all_ok && (rho_cross_canon.hi <= cross2d.lam_lo.lo());
        auto cross3d = verify_cross_3d(cross3d_path, rho_cross_canon, &ref3d);
        all_ok = all_ok
              && (cross3d.lam_hi.hi < rho_cross_canon.lo())
              && check_interval_claim(claims, verified_keys, "cross_3d_lambda_1", cross3d.lam_lo.lo(), cross3d.lam_hi.hi);

        // 12. Certified Unit-Width Cross-to-Layer Binding-Gap Ratio
        Ival gap_layer = {-(lbend.lam_lo.lo() - thmb.lam_hi.hi), lbend.lam_hi.hi - thmb.lam_lo.lo()};
        // Compute exact interval differences under FE_UPWARD:
        Ival lbend_iv = {lbend.lam_lo.neg_lo, lbend.lam_hi.hi};
        Ival thmb_iv = {thmb.lam_lo.neg_lo, thmb.lam_hi.hi};
        Ival cross2d_iv = {cross2d.lam_lo.neg_lo, cross2d.lam_hi.hi};
        Ival cross3d_iv = {cross3d.lam_lo.neg_lo, cross3d.lam_hi.hi};
        gap_layer = isub(lbend_iv, thmb_iv);
        Ival gap_cross = isub(cross2d_iv, cross3d_iv);
        Ival gap_ratio = idiv(gap_cross, gap_layer);
        all_ok = all_ok
              && gap_layer.strictly_pos() && gap_cross.strictly_pos()
              && check_interval_claim(claims, verified_keys, "binding_gap_ratio", gap_ratio.lo(), gap_ratio.hi);

        // 13. Independent FE_UPWARD Certification of ALL Analytic 1-Scalar-Trace Inequalities
        auto ot_layer_unp = verify_one_trace_row(
            false, 31, 40, 13, 20, 50, {10, -1}, 10, false, Ival::zero()
        );
        auto ot_cross_crit = verify_one_trace_row(
            true, 43, 50, 2, 5, 8, {1}, 1, false, Ival::zero()
        );
        auto ot_layer_crit = verify_one_trace_row(
            false, 33, 40, 33, 50, 8, {1000, -110, 50, -29, 20, -14, 11, -8}, 1000, false, Ival::zero()
        );
        auto ot_layer_cert = verify_one_trace_row(
            false, 209, 250, 13, 20, 8, {}, 1, true, lbend.lam_hi
        );
        // Section 7 finite-truncation coercivity scalar checks (T=3 Layer, T=6 Cross)
        Ival trunc_layer_lhs = imul(imul(from_ratio(1838, 100), Ival::from_int64(16)),
                                    iexp_neg(from_ratio(99, 20)));
        Ival trunc_layer_rhs = isub(idiv(pi2, Ival::from_int64(4)), from_ratio(1, 4));
        bool trunc_layer_ok = isub(trunc_layer_rhs, trunc_layer_lhs).strictly_pos();

        Ival trunc_cross_lhs = imul(from_ratio(3456, 1000), iexp_neg(from_ratio(258, 25)));
        Ival trunc_cross_rhs = irecip(Ival::from_int64(8 * 14 * 14));
        bool trunc_cross_ok = isub(trunc_cross_rhs, trunc_cross_lhs).strictly_pos();

        bool one_trace_ok = ot_layer_unp.ok && ot_cross_crit.ok && ot_layer_crit.ok
                         && ot_layer_cert.ok && trunc_layer_ok && trunc_cross_ok
                         && (ot_layer_unp.trace_gain.lo() > 0.043) && (ot_layer_unp.H0.hi < 0.932) && (ot_layer_unp.J.hi < 0.981) && (ot_layer_unp.near_prism_margin.lo() > 0.55)
                         && (ot_cross_crit.trace_gain.lo() > 0.421) && (ot_cross_crit.H0.hi < 0.416) && (ot_cross_crit.J.hi < 0.551) && (ot_cross_crit.near_prism_margin.lo() > 0.35) && (ot_cross_crit.cross_odd_margin.lo() > 0.23566)
                         && (ot_layer_crit.trace_gain.lo() > 0.042) && (ot_layer_crit.H0.hi < 0.744) && (ot_layer_crit.J.hi < 0.990) && (ot_layer_crit.near_prism_margin.lo() > 0.41)
                         && (ot_layer_cert.trace_gain.lo() > 0.097) && (ot_layer_cert.H0.hi < 0.723) && (ot_layer_cert.J.hi < 0.959) && (ot_layer_cert.near_prism_margin.lo() > 0.43);
        all_ok = all_ok && one_trace_ok;
        if (!quick_mode && verified_keys.size() != claims.size()) {
            all_ok = false;
        }

        // Precompute certified outward-directed 12-decimal strings BEFORE leaving FE_UPWARD!
        const std::string lb_lo_s = fmt_outward_12(lbend.lam_lo.lo(), false);
        const std::string lb_hi_s = fmt_outward_12(lbend.lam_hi.hi, true);
        const std::string tb_lo_s = fmt_outward_12(thmb.lam_lo.lo(), false);
        const std::string tb_hi_s = fmt_outward_12(thmb.lam_hi.hi, true);
        const std::string c2_lo_s = fmt_outward_12(cross2d.lam_lo.lo(), false);
        const std::string c2_hi_s = fmt_outward_12(cross2d.lam_hi.hi, true);
        const std::string c3_lo_s = fmt_outward_12(cross3d.lam_lo.lo(), false);
        const std::string c3_hi_s = fmt_outward_12(cross3d.lam_hi.hi, true);
        const std::string gr_lo_s = fmt_outward_12(gap_ratio.lo(), false);
        const std::string gr_hi_s = fmt_outward_12(gap_ratio.hi, true);
        const std::string core_c_lo_s = fmt_outward_12(core_stab.coeff.lo(), false);
        const std::string core_l2_lo_s = fmt_outward_12(core_stab.lam2_N.lo(), false);
        const std::string ot1_J_hi_s = fmt_outward_8(ot_layer_unp.J.hi, true);
        const std::string ot2_J_hi_s = fmt_outward_8(ot_cross_crit.J.hi, true);
        const std::string ot3_J_hi_s = fmt_outward_8(ot_layer_crit.J.hi, true);
        const std::string ot4_J_hi_s = fmt_outward_8(ot_layer_cert.J.hi, true);
        const std::string ot2_odd_lo_s = fmt_outward_8(ot_cross_crit.cross_odd_margin.lo(), false);
        const std::string gate_2d_slack_lo_s = fmt_outward_sci(gate_2d_slack.lo(), 12, false);
        const std::string lb_w_hi_s = fmt_outward_sci(isub(lbend.lam_hi, lbend.lam_lo).hi, 6, true);
        const std::string lb_r_hi_s = fmt_outward_sci(lbend.r_rel_hi, 3, true);
        const std::string tb_w_hi_s = fmt_outward_sci(isub(thmb.lam_hi, thmb.lam_lo).hi, 6, true);
        const std::string tb_r_hi_s = fmt_outward_sci(thmb.r_rel_hi, 3, true);
        const std::string c2_w_hi_s = fmt_outward_sci(isub(cross2d.lam_hi, cross2d.lam_lo).hi, 6, true);
        const std::string c2_r_hi_s = fmt_outward_sci(cross2d.r_rel_hi, 3, true);
        const std::string c3_w_hi_s = fmt_outward_sci(isub(cross3d.lam_hi, cross3d.lam_lo).hi, 6, true);
        const std::string c3_r_hi_s = fmt_outward_sci(cross3d.r_rel_hi, 3, true);
        const std::string an3_a_hi_s = fmt_outward_10(an3.alpha_cert.hi, true);
        const std::string an3_sm_lo_s = fmt_outward_sci(an3.strip_margin.lo(), 6, false);
        const std::string an3_e_hi_s = fmt_outward_10(an3.eps.hi, true);
        const std::string an3_sl_lo_s = fmt_outward_10(an3.proj_slack.lo(), false);
        const std::string an3_25_a_hi_s = fmt_outward_10(an3_r25.alpha_cert.hi, true);
        const std::string an3_25_sm_lo_s = fmt_outward_sci(an3_r25.strip_margin.lo(), 6, false);
        const std::string an3_25_e_hi_s = fmt_outward_10(an3_r25.eps.hi, true);
        const std::string an3_25_sl_lo_s = fmt_outward_10(an3_r25.proj_slack.lo(), false);
        const std::string anc1_a_hi_s = fmt_outward_10(an_c1.alpha_cert.hi, true);
        const std::string anc1_sm_lo_s = fmt_outward_sci(an_c1.strip_margin.lo(), 6, false);
        const std::string anc1_e_hi_s = fmt_outward_10(an_c1.eps.hi, true);
        const std::string anc1_sl_lo_s = fmt_outward_10(an_c1.proj_slack.lo(), false);
        const std::string anc2_a_hi_s = fmt_outward_10(an_c2.alpha_cert.hi, true);
        const std::string anc2_sm_lo_s = fmt_outward_sci(an_c2.strip_margin.lo(), 6, false);
        const std::string anc2_e_hi_s = fmt_outward_10(an_c2.eps.hi, true);
        const std::string anc2_sl_lo_s = fmt_outward_10(an_c2.proj_slack.lo(), false);

        bool final_round_ok = (std::fegetround() == FE_UPWARD);
        all_ok = all_ok && final_round_ok;

        // Reset to FE_TONEAREST solely for deterministic auxiliary formatting
        std::fesetround(FE_TONEAREST);

        // Deterministic stdout (byte-identical between optimized and sanitized builds)
        std::printf("VERIFIER_A_MODE %s\n", quick_mode ? "QUICK" : "FULL");
        std::printf("FE_UPWARD_VERIFIED %s\n", final_round_ok ? "PASS" : "FAIL");
        std::printf("GATE_2D_SLACK_LO %s\n", gate_2d_slack_lo_s.c_str());
        std::printf("CR_2D_SYM N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                    r2_sym.N, (long long)r2_sym.nnz_L, (long long)r2_sym.n_neg,
                    (long long)r2_sym.n_ambig, (long long)r2_sym.n_pos);
        std::printf("CR_2D_ODD N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                    r2_odd.N, (long long)r2_odd.nnz_L, (long long)r2_odd.n_neg,
                    (long long)r2_odd.n_ambig, (long long)r2_odd.n_pos);
        std::printf("LBEND_A n_tri=%lld n_p2=%lld lo=%s hi=%s width=%s r_rel_hi=%s\n",
                    (long long)lbend.n_elem, (long long)lbend.n_primal,
                    lb_lo_s.c_str(), lb_hi_s.c_str(),
                    lb_w_hi_s.c_str(), lb_r_hi_s.c_str());
        std::printf("ANALYTIC_3D_R2 m_out_num=%lld a1_num=%lld a2_num=%lld alpha_hi=%s strip_margin_lo=%s eps_hi=%s slack_lo=%s\n",
                    (long long)an3.m_out_num, (long long)an3.a1_num, (long long)an3.a2_num,
                    an3_a_hi_s.c_str(), an3_sm_lo_s.c_str(),
                    an3_e_hi_s.c_str(), an3_sl_lo_s.c_str());
        std::printf("ANALYTIC_3D_R25 m_out_num=%lld a1_num=%lld a2_num=%lld alpha_hi=%s strip_margin_lo=%s eps_hi=%s slack_lo=%s\n",
                    (long long)an3_r25.m_out_num, (long long)an3_r25.a1_num, (long long)an3_r25.a2_num,
                    an3_25_a_hi_s.c_str(), an3_25_sm_lo_s.c_str(),
                    an3_25_e_hi_s.c_str(), an3_25_sl_lo_s.c_str());
        std::printf("LOCALIZED_CORE_STABILITY_A coeff_lo=%s lam2_N_lo=%s PASS=%d\n",
                    core_c_lo_s.c_str(), core_l2_lo_s.c_str(), core_stab.ok ? 1 : 0);
        std::printf("THMA_TRIV_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                    r3_triv.N, (long long)r3_triv.nnz_L, (long long)r3_triv.n_neg,
                    (long long)r3_triv.n_ambig, (long long)r3_triv.n_pos);
        if (!quick_mode) {
            std::printf("NC_TRIV_R2_S90 N=%d n_neg=%lld n_ambig=%lld\n",
                        nc_triv_90.N, (long long)nc_triv_90.n_neg, (long long)nc_triv_90.n_ambig);
            std::printf("NC_TRIV_R2_S115 N=%d n_neg=%lld n_ambig=%lld\n",
                        nc_triv_115.N, (long long)nc_triv_115.n_neg, (long long)nc_triv_115.n_ambig);
            std::printf("THMA_ODD_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        r3_odd.N, (long long)r3_odd.nnz_L, (long long)r3_odd.n_neg,
                        (long long)r3_odd.n_ambig, (long long)r3_odd.n_pos);
            std::printf("NC_ODD_R2_S104 N=%d n_neg=%lld n_ambig=%lld\n",
                        nc_odd_104.N, (long long)nc_odd_104.n_neg, (long long)nc_odd_104.n_ambig);
            std::printf("THMA_TRIV_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        r3_triv25.N, (long long)r3_triv25.nnz_L, (long long)r3_triv25.n_neg,
                        (long long)r3_triv25.n_ambig, (long long)r3_triv25.n_pos);
            std::printf("NC_TRIV_R25_S90 N=%d n_neg=%lld n_ambig=%lld\n",
                        nc_triv25_90.N, (long long)nc_triv25_90.n_neg, (long long)nc_triv25_90.n_ambig);
            std::printf("NC_TRIV_R25_S116 N=%d n_neg=%lld n_ambig=%lld\n",
                        nc_triv25_116.N, (long long)nc_triv25_116.n_neg, (long long)nc_triv25_116.n_ambig);
            std::printf("THMA_ODD_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        r3_odd25.N, (long long)r3_odd25.nnz_L, (long long)r3_odd25.n_neg,
                        (long long)r3_odd25.n_ambig, (long long)r3_odd25.n_pos);
            std::printf("NC_ODD_R25_S104 N=%d n_neg=%lld n_ambig=%lld\n",
                        nc_odd25_104.N, (long long)nc_odd25_104.n_neg, (long long)nc_odd25_104.n_ambig);
        }
        std::printf("THMB_A n_tet=%lld n_p3=%lld lo=%s hi=%s width=%s r_rel_hi=%s\n",
                    (long long)thmb.n_elem, (long long)thmb.n_primal,
                    tb_lo_s.c_str(), tb_hi_s.c_str(),
                    tb_w_hi_s.c_str(), tb_r_hi_s.c_str());

        std::printf("CROSS_2D_NN N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                    rc2_nn.N, (long long)rc2_nn.nnz_L, (long long)rc2_nn.n_neg,
                    (long long)rc2_nn.n_ambig, (long long)rc2_nn.n_pos);
        std::printf("CROSS_2D_DN N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                    rc2_dn.N, (long long)rc2_dn.nnz_L, (long long)rc2_dn.n_neg,
                    (long long)rc2_dn.n_ambig, (long long)rc2_dn.n_pos);
        std::printf("CROSS2D_A n_tri=%lld n_p2=%lld lo=%s hi=%s width=%s r_rel_hi=%s\n",
                    (long long)cross2d.n_elem, (long long)cross2d.n_primal,
                    c2_lo_s.c_str(), c2_hi_s.c_str(),
                    c2_w_hi_s.c_str(), c2_r_hi_s.c_str());
        std::printf("ANALYTIC_CROSS_R2 m_out_num=%lld a1_num=%lld a2_num=%lld alpha_hi=%s strip_margin_lo=%s eps_hi=%s slack_lo=%s\n",
                    (long long)an_c1.m_out_num, (long long)an_c1.a1_num, (long long)an_c1.a2_num,
                    anc1_a_hi_s.c_str(), anc1_sm_lo_s.c_str(),
                    anc1_e_hi_s.c_str(), anc1_sl_lo_s.c_str());
        std::printf("ANALYTIC_CROSS_R25 m_out_num=%lld a1_num=%lld a2_num=%lld alpha_hi=%s strip_margin_lo=%s eps_hi=%s slack_lo=%s\n",
                    (long long)an_c2.m_out_num, (long long)an_c2.a1_num, (long long)an_c2.a2_num,
                    anc2_a_hi_s.c_str(), anc2_sm_lo_s.c_str(),
                    anc2_e_hi_s.c_str(), anc2_sl_lo_s.c_str());
        std::printf("CROSS_THMA_NNN_TRIV_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                    rc1_ntriv.N, (long long)rc1_ntriv.nnz_L, (long long)rc1_ntriv.n_neg,
                    (long long)rc1_ntriv.n_ambig, (long long)rc1_ntriv.n_pos);
        if (!quick_mode) {
            std::printf("CROSS_NC_NNN_TRIV_R2_S70 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc1_nc_ntriv_70.N, (long long)rc1_nc_ntriv_70.n_neg, (long long)rc1_nc_ntriv_70.n_ambig);
            std::printf("CROSS_NC_NNN_TRIV_R2_S138 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc1_nc_ntriv_138.N, (long long)rc1_nc_ntriv_138.n_neg, (long long)rc1_nc_ntriv_138.n_ambig);
            std::printf("CROSS_THMA_NNN_ODD_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc1_nodd.N, (long long)rc1_nodd.nnz_L, (long long)rc1_nodd.n_neg,
                        (long long)rc1_nodd.n_ambig, (long long)rc1_nodd.n_pos);
            std::printf("CROSS_NC_NNN_ODD_R2_S120 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc1_nc_nodd_120.N, (long long)rc1_nc_nodd_120.n_neg, (long long)rc1_nc_nodd_120.n_ambig);
            std::printf("CROSS_THMA_DNN_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc1_dnn.N, (long long)rc1_dnn.nnz_L, (long long)rc1_dnn.n_neg,
                        (long long)rc1_dnn.n_ambig, (long long)rc1_dnn.n_pos);
            std::printf("CROSS_NC_DNN_R2_S115 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc1_nc_dnn_115.N, (long long)rc1_nc_dnn_115.n_neg, (long long)rc1_nc_dnn_115.n_ambig);
            std::printf("CROSS_THMA_DDN_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc1_ddn.N, (long long)rc1_ddn.nnz_L, (long long)rc1_ddn.n_neg,
                        (long long)rc1_ddn.n_ambig, (long long)rc1_ddn.n_pos);
            std::printf("CROSS_THMA_DDD_R2_S103 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc1_ddd.N, (long long)rc1_ddd.nnz_L, (long long)rc1_ddd.n_neg,
                        (long long)rc1_ddd.n_ambig, (long long)rc1_ddd.n_pos);
            std::printf("CROSS_THMA_NNN_TRIV_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc2_ntriv.N, (long long)rc2_ntriv.nnz_L, (long long)rc2_ntriv.n_neg,
                        (long long)rc2_ntriv.n_ambig, (long long)rc2_ntriv.n_pos);
            std::printf("CROSS_NC_NNN_TRIV_R25_S70 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc2_nc_ntriv_70.N, (long long)rc2_nc_ntriv_70.n_neg, (long long)rc2_nc_ntriv_70.n_ambig);
            std::printf("CROSS_NC_NNN_TRIV_R25_S120 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc2_nc_ntriv_120.N, (long long)rc2_nc_ntriv_120.n_neg, (long long)rc2_nc_ntriv_120.n_ambig);
            std::printf("CROSS_THMA_NNN_ODD_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc2_nodd.N, (long long)rc2_nodd.nnz_L, (long long)rc2_nodd.n_neg,
                        (long long)rc2_nodd.n_ambig, (long long)rc2_nodd.n_pos);
            std::printf("CROSS_NC_NNN_ODD_R25_S110 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc2_nc_nodd_110.N, (long long)rc2_nc_nodd_110.n_neg, (long long)rc2_nc_nodd_110.n_ambig);
            std::printf("CROSS_THMA_DNN_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc2_dnn.N, (long long)rc2_dnn.nnz_L, (long long)rc2_dnn.n_neg,
                        (long long)rc2_dnn.n_ambig, (long long)rc2_dnn.n_pos);
            std::printf("CROSS_NC_DNN_R25_S110 N=%d n_neg=%lld n_ambig=%lld\n",
                        rc2_nc_dnn_110.N, (long long)rc2_nc_dnn_110.n_neg, (long long)rc2_nc_dnn_110.n_ambig);
            std::printf("CROSS_THMA_DDN_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc2_ddn.N, (long long)rc2_ddn.nnz_L, (long long)rc2_ddn.n_neg,
                        (long long)rc2_ddn.n_ambig, (long long)rc2_ddn.n_pos);
            std::printf("CROSS_THMA_DDD_R25_S41_40 N=%d nnz_L=%lld n_neg=%lld n_ambig=%lld n_pos=%lld\n",
                        rc2_ddd.N, (long long)rc2_ddd.nnz_L, (long long)rc2_ddd.n_neg,
                        (long long)rc2_ddd.n_ambig, (long long)rc2_ddd.n_pos);
        }
        std::printf("CROSS3D_A n_tet=%lld n_p3=%lld lo=%s hi=%s width=%s r_rel_hi=%s\n",
                    (long long)cross3d.n_elem, (long long)cross3d.n_primal,
                    c3_lo_s.c_str(), c3_hi_s.c_str(),
                    c3_w_hi_s.c_str(), c3_r_hi_s.c_str());
        std::printf("BINDING_GAP_RATIO_A lo=%s hi=%s\n", gr_lo_s.c_str(), gr_hi_s.c_str());
        std::printf("ONE_TRACE_ANALYTIC_A layer_unp_J_hi=%s cross_crit_J_hi=%s layer_crit_J_hi=%s layer_cert_J_hi=%s cross_odd_lo=%s trunc_ok=%d PASS=%d\n",
                    ot1_J_hi_s.c_str(), ot2_J_hi_s.c_str(), ot3_J_hi_s.c_str(), ot4_J_hi_s.c_str(),
                    ot2_odd_lo_s.c_str(), (trunc_layer_ok && trunc_cross_ok) ? 1 : 0,
                    one_trace_ok ? 1 : 0);
        std::printf("CLAIMS_VERIFIED_COUNT %zu/%zu\n", verified_keys.size(), claims.size());
        std::printf("CLAIMS_CHECK %s\n", all_ok ? "PASS" : "FAIL");

        if (show_timing) {
            auto t1 = std::chrono::steady_clock::now();
            double dt = std::chrono::duration<double>(t1 - t0).count();
            std::fprintf(stderr, "TIMING wall_s=%.3f peak_rss_mb=%.1f\n", dt, get_peak_rss_mb());
        }
        return all_ok ? 0 : 1;
    } catch (const std::exception& ex) {
        std::fprintf(stderr, "FATAL EXCEPTION: %s\n", ex.what());
        return 10;
    }
}
