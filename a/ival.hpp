#pragma once
#pragma STDC FENV_ACCESS ON

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <limits>

namespace fver {

// Explicit NaN-propagating maximum (never std::max or std::fmax).
static inline double nan_max(double a, double b) noexcept {
    if (std::isnan(a) || std::isnan(b)) {
        return std::numeric_limits<double>::quiet_NaN();
    }
    return (a >= b) ? a : b;
}

// Interval [lo, hi] stored as {neg_lo = -lo, hi = hi} under permanent FE_UPWARD.
struct Ival {
    double neg_lo;
    double hi;

    static inline Ival zero() noexcept { return {0.0, 0.0}; }
    static inline Ival one() noexcept { return {-1.0, 1.0}; }
    static inline Ival nan() noexcept {
        double q = std::numeric_limits<double>::quiet_NaN();
        return {q, q};
    }

    static inline Ival from_double_exact(double v) noexcept {
        if (!std::isfinite(v)) return nan();
        return {-v, v};
    }

    static inline Ival from_int64(int64_t v) noexcept {
        if (v == std::numeric_limits<int64_t>::min()) return nan();
        volatile int64_t vv = v;
        volatile int64_t nv = -v;
        double hi_val = static_cast<double>(vv);
        double neg_lo_val = static_cast<double>(nv);
        return {neg_lo_val, hi_val};
    }

    inline bool is_finite() const noexcept {
        return std::isfinite(neg_lo) && std::isfinite(hi);
    }
    inline bool strictly_pos() const noexcept {
        return is_finite() && (neg_lo < 0.0);
    }
    inline bool strictly_neg() const noexcept {
        return is_finite() && (hi < 0.0);
    }
    inline double lo() const noexcept { return -neg_lo; }
    inline double width() const noexcept { return hi + neg_lo; }
};

static inline Ival iadd(Ival a, Ival b) noexcept {
    return {a.neg_lo + b.neg_lo, a.hi + b.hi};
}

static inline Ival isub(Ival a, Ival b) noexcept {
    return {a.neg_lo + b.hi, a.hi + b.neg_lo};
}

static inline Ival ineg(Ival a) noexcept {
    return {a.hi, a.neg_lo};
}

static inline Ival imul(Ival a, Ival b) noexcept {
    if (!a.is_finite() || !b.is_finite()) return Ival::nan();
    double p1 = a.neg_lo * b.neg_lo;
    double p2 = (-a.neg_lo) * b.hi;
    double p3 = a.hi * (-b.neg_lo);
    double p4 = a.hi * b.hi;
    double hi = nan_max(nan_max(p1, p2), nan_max(p3, p4));

    double q1 = (-a.neg_lo) * b.neg_lo;
    double q2 = a.neg_lo * b.hi;
    double q3 = (-a.hi) * (-b.neg_lo);
    double q4 = (-a.hi) * b.hi;
    double neg_lo = nan_max(nan_max(q1, q2), nan_max(q3, q4));
    return {neg_lo, hi};
}

static inline Ival isqr(Ival a) noexcept {
    if (!a.is_finite()) return Ival::nan();
    if (a.neg_lo <= 0.0) {
        double lo = -a.neg_lo;
        double neg_lo = (-lo) * lo;
        double hi = a.hi * a.hi;
        return {neg_lo, hi};
    } else if (a.hi <= 0.0) {
        double neg_lo = (-a.hi) * a.hi;
        double hi = a.neg_lo * a.neg_lo;
        return {neg_lo, hi};
    } else {
        double m = nan_max(a.neg_lo, a.hi);
        return {0.0, m * m};
    }
}

static inline Ival irecip(Ival d) noexcept {
    if (!d.is_finite()) return Ival::nan();
    if (d.neg_lo < 0.0) {
        double r_hi = 1.0 / (-d.neg_lo);
        double r_neg_lo = (-1.0) / d.hi;
        return {r_neg_lo, r_hi};
    } else if (d.hi < 0.0) {
        double r_hi = (-1.0) / d.neg_lo;
        double r_neg_lo = 1.0 / (-d.hi);
        return {r_neg_lo, r_hi};
    }
    return Ival::nan();
}

static inline Ival idiv(Ival a, Ival d) noexcept {
    return imul(a, irecip(d));
}

static inline Ival isqrt(Ival a) noexcept {
    if (!a.is_finite() || a.neg_lo > 0.0) return Ival::nan();
    double lo = -a.neg_lo;
    double s_hi = std::sqrt(a.hi);
    double s_neg_lo = 0.0;
    if (lo > 0.0) {
        // Under FE_UPWARD, s_lo_up >= sqrt(lo) > 0, so (-lo)/s_lo_up >= -sqrt(lo).
        volatile double s_lo_up = std::sqrt(lo);
        s_neg_lo = (-lo) / static_cast<double>(s_lo_up);
    }
    return {s_neg_lo, s_hi};
}

static inline Ival from_int128(__int128 v) noexcept {
    if (v == 0) return Ival::zero();
    bool neg = (v < 0);
    unsigned __int128 av = neg ? static_cast<unsigned __int128>(-v)
                               : static_cast<unsigned __int128>(v);
    constexpr unsigned __int128 MASK52 = (static_cast<unsigned __int128>(1) << 52) - 1;
    uint64_t c0 = static_cast<uint64_t>(av & MASK52);
    uint64_t c1 = static_cast<uint64_t>((av >> 52) & MASK52);
    uint64_t c2 = static_cast<uint64_t>(av >> 104);
    const double P52 = 4503599627370496.0; // exact 2^52
    const double P104 = P52 * P52;         // exact 2^104
    Ival res = {-static_cast<double>(c0), static_cast<double>(c0)};
    if (c1 != 0) {
        res = iadd(res, imul({-static_cast<double>(c1), static_cast<double>(c1)}, {-P52, P52}));
    }
    if (c2 != 0) {
        res = iadd(res, imul({-static_cast<double>(c2), static_cast<double>(c2)}, {-P104, P104}));
    }
    return neg ? ineg(res) : res;
}

static inline Ival from_ratio(int64_t num, int64_t den) noexcept {
    return idiv(Ival::from_int64(num), Ival::from_int64(den));
}

// Certified interval for arctan(1/m) for integer m >= 5 via alternating series.
static inline Ival iatan_inv_int(int64_t m) noexcept {
    Ival inv_m = irecip(Ival::from_int64(m));
    Ival inv_m2 = isqr(inv_m);
    Ival term = inv_m;
    Ival sum = Ival::zero();
    constexpr int K = 14;
    for (int k = 0; k < 2 * K; ++k) {
        Ival add_t = idiv(term, Ival::from_int64(2 * k + 1));
        if ((k & 1) == 0) sum = iadd(sum, add_t);
        else sum = isub(sum, add_t);
        term = imul(term, inv_m2);
    }
    // Remainder is in [0, term / (4*K + 1)] because 2*K is even (next term positive).
    Ival rem_hi = idiv(term, Ival::from_int64(4 * K + 1));
    return iadd(sum, {0.0, rem_hi.hi});
}

// Certified interval for pi via Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239).
static inline Ival pi_ival() noexcept {
    Ival a5 = iatan_inv_int(5);
    Ival a239 = iatan_inv_int(239);
    return isub(imul(Ival::from_int64(16), a5), imul(Ival::from_int64(4), a239));
}

// Certified interval for exp(-x) with x >= 0 via halving + alternating Taylor series.
static inline Ival iexp_neg(Ival x) noexcept {
    if (!x.is_finite() || x.neg_lo > 0.0) return Ival::nan();
    // Choose m so y = x / 2^m <= 0.25
    int m = 0;
    double scale = 1.0;
    while (x.hi / scale > 0.25 && m < 20) {
        scale *= 2.0;
        m++;
    }
    Ival inv_scale = Ival::from_double_exact(1.0 / scale); // exact power of 2
    Ival y = imul(x, inv_scale);
    // Alternating Taylor sum_{k=0}^{2K-1} (-y)^k / k! + [0, y^{2K}/(2K)!]
    constexpr int K = 10;
    Ival sum = Ival::one();
    Ival term = Ival::one();
    for (int k = 1; k < 2 * K; ++k) {
        term = idiv(imul(term, y), Ival::from_int64(k));
        if ((k & 1) == 0) sum = iadd(sum, term);
        else sum = isub(sum, term);
    }
    term = idiv(imul(term, y), Ival::from_int64(2 * K));
    Ival e_y = iadd(sum, {0.0, term.hi});
    if (e_y.neg_lo > 0.0) e_y.neg_lo = 0.0; // exp(-y) > 0
    for (int i = 0; i < m; ++i) {
        e_y = isqr(e_y);
    }
    return e_y;
}

// Certified interval for tanh(x) = (1 - exp(-2x)) / (1 + exp(-2x)) for x >= 0.
static inline Ival itanh(Ival x) noexcept {
    if (!x.is_finite() || x.neg_lo > 0.0) return Ival::nan();
    Ival e2 = iexp_neg(imul(Ival::from_int64(2), x));
    return idiv(isub(Ival::one(), e2), iadd(Ival::one(), e2));
}

// Certified interval for coth(x) = (1 + exp(-2x)) / (1 - exp(-2x)) for x > 0.
static inline Ival icoth(Ival x) noexcept {
    if (!x.strictly_pos()) return Ival::nan();
    Ival e2 = iexp_neg(imul(Ival::from_int64(2), x));
    return idiv(iadd(Ival::one(), e2), isub(Ival::one(), e2));
}

// Certified interval for sin(x) on 0 <= x <= 4 via alternating Taylor series.
// For 0 <= x <= 4 and 2K = 18 terms (k = 0..17), terms decrease monotonically
// from k = 2 onward and the first omitted term (+x^37/37!) is positive.
static inline Ival isin_small(Ival x) noexcept {
    if (!x.is_finite() || x.neg_lo > 0.0 || x.hi > 4.0) return Ival::nan();
    Ival x2 = isqr(x);
    Ival term = x;
    Ival sum = Ival::zero();
    constexpr int K = 9;
    for (int k = 0; k < 2 * K; ++k) {
        if ((k & 1) == 0) sum = iadd(sum, term);
        else sum = isub(sum, term);
        term = idiv(imul(term, x2), Ival::from_int64(static_cast<int64_t>(2 * k + 2) * (2 * k + 3)));
    }
    return iadd(sum, {0.0, term.hi});
}

// Certified interval for cos(x) on 0 <= x <= 4 via alternating Taylor series.
// For 0 <= x <= 4 and 2K = 18 terms (k = 0..17), first omitted term (+x^36/36!) is positive.
static inline Ival icos_small(Ival x) noexcept {
    if (!x.is_finite() || x.neg_lo > 0.0 || x.hi > 4.0) return Ival::nan();
    Ival x2 = isqr(x);
    Ival term = Ival::one();
    Ival sum = Ival::zero();
    constexpr int K = 9;
    for (int k = 0; k < 2 * K; ++k) {
        if ((k & 1) == 0) sum = iadd(sum, term);
        else sum = isub(sum, term);
        term = idiv(imul(term, x2), Ival::from_int64(static_cast<int64_t>(2 * k + 1) * (2 * k + 2)));
    }
    return iadd(sum, {0.0, term.hi});
}

static inline Ival itan_small(Ival x) noexcept {
    return idiv(isin_small(x), icos_small(x));
}

static inline Ival icot_small(Ival x) noexcept {
    return idiv(icos_small(x), isin_small(x));
}

// Runtime verification of permanent hardware FE_UPWARD and interval self-tests.
static inline bool verify_fe_upward() noexcept {
    if (std::fesetround(FE_UPWARD) != 0) return false;
    if (std::fegetround() != FE_UPWARD) return false;
    volatile double one = 1.0;
    volatile double three = 3.0;
    volatile double tiny = 1e-30;
    volatile double up1 = one + tiny;
    volatile double up2 = (-one) + tiny;
    volatile double q_pos = one / three;
    volatile double q_neg = (-one) / three;
    if (!(up1 > 1.0)) return false;
    if (!(up2 > -1.0)) return false;
    if (!((q_pos + q_neg) > 0.0)) return false;

    // NaN propagation self-test
    double qnan = std::numeric_limits<double>::quiet_NaN();
    if (!std::isnan(nan_max(qnan, 1.0)) || !std::isnan(nan_max(1.0, qnan))) return false;
    if (isqr(Ival::nan()).is_finite() || irecip(Ival::nan()).is_finite()) return false;

    // int64 outward rounding self-test at 2^53 + 1
    int64_t big = (1LL << 53) + 1LL;
    Ival ib = Ival::from_int64(big);
    if (!(ib.lo() == static_cast<double>(1LL << 53) &&
          ib.hi == static_cast<double>((1LL << 53) + 2LL))) {
        return false;
    }

    // isqrt self-test at 2.0
    Ival s2 = isqrt(Ival::from_double_exact(2.0));
    Ival s2_sq = isqr(s2);
    if (!s2.is_finite() || !(s2_sq.lo() <= 2.0 && s2_sq.hi >= 2.0)) return false;

    // pi_ival self-test
    Ival pi = pi_ival();
    if (!pi.is_finite() || !(pi.lo() > 3.1415926535897 && pi.hi < 3.1415926535899)) return false;

    // iexp_neg self-test at 1.0 (e^-1 = 0.3678794411714423...)
    Ival em1 = iexp_neg(Ival::one());
    if (!em1.is_finite() || !(em1.lo() > 0.36787944117 && em1.hi < 0.36787944118)) return false;

    // isin_small / icos_small self-test at 1.0 (sin^2 + cos^2 contains 1.0)
    Ival s1 = isin_small(Ival::one());
    Ival c1 = icos_small(Ival::one());
    Ival pyth = iadd(isqr(s1), isqr(c1));
    if (!pyth.is_finite() || !(pyth.lo() <= 1.0 && pyth.hi >= 1.0)) return false;
    if (!(s1.lo() > 0.8414709848 && s1.hi < 0.8414709849)) return false;
    if (!(c1.lo() > 0.5403023058 && c1.hi < 0.5403023059)) return false;

    return std::fegetround() == FE_UPWARD;
}

} // namespace fver
