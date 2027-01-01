#pragma once

#include "ival.hpp"

#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace fver {

// Minimal arbitrary-precision signed integer (base 10^9) for exact reference matrix inversion.
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    bool neg = false;
    std::vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t av = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            while (av > 0) { d.push_back(static_cast<uint32_t>(av % BASE)); av /= BASE; }
        } else if (v > 0) {
            uint64_t av = static_cast<uint64_t>(v);
            while (av > 0) { d.push_back(static_cast<uint32_t>(av % BASE)); av /= BASE; }
        }
    }

    bool is_zero() const noexcept { return d.empty(); }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) neg = false;
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) noexcept {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry;
            if (i < a.d.size()) s += a.d[i];
            if (i < b.d.size()) s += b.d[i];
            r.d[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        r.trim();
        return r;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t s = static_cast<int64_t>(a.d[i]) - borrow - (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0);
            if (s < 0) { s += BASE; borrow = 1; } else { borrow = 0; }
            r.d[i] = static_cast<uint32_t>(s);
        }
        r.trim();
        return r;
    }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg = !r.neg;
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) {
            BigInt r = add_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        } else {
            BigInt r = sub_abs(o, *this);
            r.neg = o.neg;
            r.trim();
            return r;
        }
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.d.size();
            while (carry > 0) {
                uint64_t cur = r.d[k] + carry;
                r.d[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    static BigInt mul_u32(const BigInt& a, uint32_t m) {
        if (a.is_zero() || m == 0) return BigInt(0);
        BigInt r;
        r.d.resize(a.d.size(), 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(a.d[i]) * m + carry;
            r.d[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        r.trim();
        return r;
    }

    // Unsigned divmod: returns {q, rem} for |a| / |b| (b != 0)
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt div by zero");
        int c = cmp_abs(a, b);
        if (c < 0) {
            BigInt rem = a; rem.neg = false;
            return {BigInt(0), rem};
        }
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint64_t dv = b.d[0];
            BigInt q;
            q.d.resize(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0;) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / dv);
                rem = cur % dv;
            }
            q.trim();
            return {q, BigInt(static_cast<int64_t>(rem))};
        }
        // Long division in base 10^9 with binary search per limb
        BigInt q;
        q.d.resize(a.d.size(), 0);
        BigInt rem(0);
        BigInt b_abs = b; b_abs.neg = false;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i] != 0) rem.d.push_back(a.d[i]);
            if (cmp_abs(rem, b_abs) < 0) {
                q.d[i] = 0;
                continue;
            }
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = mul_u32(b_abs, mid);
                int cmp = cmp_abs(prod, rem);
                if (cmp <= 0) {
                    best = mid;
                    lo = mid + 1;
                } else {
                    if (mid == 0) break;
                    hi = mid - 1;
                }
            }
            q.d[i] = best;
            rem = sub_abs(rem, mul_u32(b_abs, best));
        }
        q.trim();
        rem.trim();
        return {q, rem};
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a.neg = false;
        b.neg = false;
        while (!b.is_zero()) {
            BigInt r = divmod_abs(a, b).second;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    bool fits_int64() const noexcept {
        if (d.size() > 2) return false;
        uint64_t v = 0;
        if (d.size() >= 2) v += static_cast<uint64_t>(d[1]) * BASE;
        if (d.size() >= 1) v += d[0];
        return v <= static_cast<uint64_t>(9000000000000000000ULL);
    }

    int64_t to_int64() const {
        if (!fits_int64()) throw std::runtime_error("BigInt overflow int64");
        int64_t v = 0;
        if (d.size() >= 2) v += static_cast<int64_t>(d[1]) * static_cast<int64_t>(BASE);
        if (d.size() >= 1) v += static_cast<int64_t>(d[0]);
        return neg ? -v : v;
    }
};

struct BigRat {
    BigInt num;
    BigInt den;

    BigRat() : num(0), den(1) {}
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(int64_t n, int64_t d) : num(n), den(d) { normalize(); }
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denom");
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den.neg) { num = -num; den = -den; }
        BigInt g = BigInt::gcd(num, den);
        if (!(g.d.size() == 1 && g.d[0] == 1)) {
            bool s = num.neg;
            num = BigInt::divmod_abs(num, g).first;
            num.neg = s;
            den = BigInt::divmod_abs(den, g).first;
        }
    }

    bool is_zero() const noexcept { return num.is_zero(); }

    BigRat operator+(const BigRat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        return BigRat(num * o.den + o.num * den, den * o.den);
    }
    BigRat operator-(const BigRat& o) const {
        if (o.is_zero()) return *this;
        if (is_zero()) return BigRat(-o.num, o.den);
        return BigRat(num * o.den - o.num * den, den * o.den);
    }
    BigRat operator*(const BigRat& o) const {
        if (is_zero() || o.is_zero()) return BigRat(0);
        return BigRat(num * o.num, den * o.den);
    }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat div by zero");
        if (is_zero()) return BigRat(0);
        return BigRat(num * o.den, den * o.num);
    }
    bool operator==(const BigRat& o) const {
        return num.neg == o.num.neg && num.d == o.num.d && den.d == o.den.d;
    }

    Ival to_ival() const {
        return from_ratio(num.to_int64(), den.to_int64());
    }
};

static inline std::vector<std::vector<BigRat>> exact_mat_inv(const std::vector<std::vector<BigRat>>& M) {
    const size_t n = M.size();
    std::vector<std::vector<BigRat>> A(n, std::vector<BigRat>(2 * n));
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) A[i][j] = M[i][j];
        A[i][n + i] = BigRat(1);
    }
    for (size_t col = 0; col < n; ++col) {
        size_t piv = n;
        for (size_t row = col; row < n; ++row) {
            if (!A[row][col].is_zero()) { piv = row; break; }
        }
        if (piv == n) throw std::runtime_error("Singular matrix in exact_mat_inv");
        if (piv != col) std::swap(A[col], A[piv]);
        BigRat pv = A[col][col];
        for (size_t j = col; j < 2 * n; ++j) {
            if (!A[col][j].is_zero()) A[col][j] = A[col][j] / pv;
        }
        for (size_t row = 0; row < n; ++row) {
            if (row == col || A[row][col].is_zero()) continue;
            BigRat fac = A[row][col];
            for (size_t j = col; j < 2 * n; ++j) {
                if (!A[col][j].is_zero()) A[row][j] = A[row][j] - fac * A[col][j];
            }
        }
    }
    std::vector<std::vector<BigRat>> inv(n, std::vector<BigRat>(n));
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) inv[i][j] = A[i][n + j];
    }
    return inv;
}

} // namespace fver
