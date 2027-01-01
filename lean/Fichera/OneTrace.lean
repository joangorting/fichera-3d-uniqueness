import Init
import Fichera.Rat
import Fichera.TraceKernel

/-!
# Purely Analytic 1-Scalar-Trace Rational & Algebraic Certificates

Certifies every scalar constant and algebraic step of the purely analytic 1-scalar-trace
uniqueness proof (for both the 3D Dirichlet Fichera Layer and 3D Dirichlet Fichera Cross)
in exact rational arithmetic (`by decide` in `Q`), lifted to any `OrderedField R`:

1. `sqrt(2)` rational enclosure and elementary `coth` tail bound at `s = 54/10`:
   `2 * (54/10) * exp(-54/5) / (1 - exp(-54/5)) < 1/1000`.
2. Row 1 (Layer unperturbed, `D`, `g = 31/40`, `a = 13/20`, `B = 50`, 2-mode trial `(1, -1/10)`):
   `P < -16/1000 < 0`, `C > 0`, `k < pi`, `ka < pi/2`, `A + D_0/3 > 43/1000 > 0`,
   `W_0 < 1/20`, near-trace margins, `rho < tanh(g*a)`, `H_0 < 932/1000`, `J < 981/1000 < 1`.
3. Row 2 (Cross critical, `N`, `g = 43/50`, `a = 2/5`, `B = 8`, 1-mode trial `(1)`):
   `P < -79/1000 < 0`, `L > 0`, `k < pi/2`, `ka < pi/2`, `A + D_0/3 > 421/1000 > 0`,
   `W_0 < 1/20`, near-trace/prism margin `> 35/100`, `rho < tanh(g*a)`, `H_0 < 416/1000`,
   `J < 551/1000 < 1`, and coordinate-odd margin `1 - (L + W_0)/(pi/2)^2 - 1/(2B) > 23566/100000 > 0`.
4. Row 3 (Layer critical, `D`, `g = 33/40`, `a = 33/50`, `B = 8`, 8-mode trial):
   `P < -2/1000 < 0`, `C > 0`, `k < pi`, `ka < pi/2`, `A + D_0/3 > 42/1000 > 0`,
   `W_0 < 1/20`, near-trace/prism margin `> 41/100`, `rho < tanh(g*a)`, `H_0 < 744/1000`, `J < 990/1000 < 1`.
5. Row 4 (Layer comparison using certified `lbend_hi = 9.17005250`, `D`, `g = 209/250`, `a = 13/20`, `B = 8`):
   `lbend_hi < pi_lo^2 - g^2`, `C > 0`, `k < pi`, `ka < pi/2`, `A + D_0/3 > 97/1000 > 0`,
   `W_0 < 1/20`, near-trace/prism margin `> 43/100`, `rho < tanh(g*a)`, `H_0 < 723/1000`, `J < 959/1000 < 1`.
6. Section 7 finite-truncation coercivity rational checks:
   - Layer `T = 3`: `2 * (919/100) * 16 * exp(-99/20) < pi^2/4 - 1/4`.
   - Cross `T = 6`: `2 * (1728/1000) * exp(-258/25) < 1 / (8 * 14^2)`.
7. Abstract 1-trace nonnegativity composition lemma (`one_trace_kernel_nonneg`) and
   direct composition with `no_negative_two_plane_of_linear_kernel_nonneg`.
-/

namespace Fichera

/-!
## 1. Certified `sqrt(2)` Enclosure & `coth` Tail Bound
-/

/-- Certified rational lower and upper bounds on `sqrt(2)`. -/
def sqrt2_lo : Q := Q.mk' 35355339 25000000
def sqrt2_hi : Q := Q.mk' 141421357 100000000

theorem sqrt2_lo_pos : Q.lt Q.zero sqrt2_lo := by decide
theorem sqrt2_lo_sq_le_two : Q.le (Q.sq sqrt2_lo) (Q.ofInt 2) := by decide
theorem two_le_sqrt2_hi_sq : Q.le (Q.ofInt 2) (Q.sq sqrt2_hi) := by decide

/-- Enclosure of `sqrt(2)` in any `OrderedField R`. -/
theorem sqrt2_enclosure {R : Type} (F : OrderedField R) {s2 : R}
    (hs2_nn : F.le F.zero s2) (hs2_sq : F.sq s2 = F.embedNat 2) :
    F.le (F.embedQ sqrt2_lo) s2 ∧ F.le s2 (F.embedQ sqrt2_hi) := by
  have hlo_nn : F.le F.zero (F.embedQ sqrt2_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt sqrt2_lo_pos)
  have hhi_nn : F.le F.zero (F.embedQ sqrt2_hi) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  constructor
  · apply F.le_of_sq_le_sq_of_nonneg hlo_nn hs2_nn
    rw [hs2_sq, ← F.embedQ_sq, ← F.embedQ_ofNat 2]
    exact F.embedQ_le_mono sqrt2_lo_sq_le_two
  · apply F.le_of_sq_le_sq_of_nonneg hs2_nn hhi_nn
    rw [hs2_sq, ← F.embedQ_sq, ← F.embedQ_ofNat 2]
    exact F.embedQ_le_mono two_le_sqrt2_hi_sq

-- Elementary coth tail bound at s = 54/10: 2*(54/10)*e^{-54/5}/(1 - e^{-54/5}) < 1/1000
def coth_tail_u1 : Q := Q.mk' 5091681 10000000
def coth_tail_u2 : Q := Q.mk' 1296261 5000000
def coth_tail_u4 : Q := Q.mk' 336059 5000000
def coth_tail_u8 : Q := Q.mk' 1807 400000
def coth_tail_e_hi : Q := Q.mk' 2041 100000000

theorem coth_tail_hu1 : Q.le (expNegTaylor6 (Q.mk' 27 40)) coth_tail_u1 := by decide
theorem coth_tail_hu2 : Q.le (Q.sq coth_tail_u1) coth_tail_u2 := by decide
theorem coth_tail_hu4 : Q.le (Q.sq coth_tail_u2) coth_tail_u4 := by decide
theorem coth_tail_hu8 : Q.le (Q.sq coth_tail_u4) coth_tail_u8 := by decide
theorem coth_tail_hu16 : Q.le (Q.sq coth_tail_u8) coth_tail_e_hi := by decide
theorem coth_tail_den_pos : (0 : Int) < (Q.sub Q.one coth_tail_e_hi).num := by decide
theorem coth_tail_excess_Q :
    Q.lt (Q.divPos (Q.mul (Q.mk' 54 5) coth_tail_e_hi)
                   (Q.sub Q.one coth_tail_e_hi) coth_tail_den_pos)
         (Q.mk' 1 1000) := by decide

/--
**Elementary `coth` Tail Bound at `s = 54/10` in Any Ordered Field:**
For `e16 = exp(-2*(54/10)/16) = exp(-27/40)` satisfying `0 <= e16 <= expNegTaylor6 (27/40)`,
setting `e = e16^16 = exp(-54/5)`, we have `2*(54/10)*e / (1 - e) < 1/1000`.
Since `s -> 2*s / (exp(2*s) - 1)` is decreasing for `s > 0`, this justifies
`gamma_i * coth(gamma_i) <= gamma_i + 1/1000` for every mode with `gamma_i >= 54/10`.
-/
theorem coth_tail_bound_at_54_10 {R : Type} (F : OrderedField R) {e16 : R}
    (he_nn : F.le F.zero e16)
    (he_hi : F.le e16 (F.embedQ (expNegTaylor6 (Q.mk' 27 40)))) :
    let e := F.sq (F.sq (F.sq (F.sq e16)))
    F.lt (F.div (F.mul (F.embedQ (Q.mk' 54 5)) e) (F.sub F.one e))
         (F.embedQ (Q.mk' 1 1000)) := by
  intro e
  have he_le : F.le e (F.embedQ coth_tail_e_hi) := by
    apply F.pow16_le_of_chain he_nn (F.le_trans he_hi (F.embedQ_le_mono coth_tail_hu1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono coth_tail_hu2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono coth_tail_hu4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono coth_tail_hu8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono coth_tail_hu16
  have he_zero : F.le F.zero e := F.sq_nonneg _
  have hden_lo_pos : F.lt F.zero (F.sub F.one (F.embedQ coth_tail_e_hi)) := by
    rw [← F.embedQ_one, ← F.embedQ_sub, ← F.embedQ_zero]
    exact F.embedQ_lt_mono ((Q.pos_iff _).mpr coth_tail_den_pos)
  have hden_ge : F.le (F.sub F.one (F.embedQ coth_tail_e_hi)) (F.sub F.one e) :=
    F.sub_le_sub (F.le_refl F.one) he_le
  have h54_nn : F.le F.zero (F.embedQ (Q.mk' 54 5)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hnum_le : F.le (F.mul (F.embedQ (Q.mk' 54 5)) e)
                      (F.mul (F.embedQ (Q.mk' 54 5)) (F.embedQ coth_tail_e_hi)) :=
    F.mul_le_mul_of_nonneg_left he_le h54_nn
  have hnum_nn : F.le F.zero (F.mul (F.embedQ (Q.mk' 54 5)) e) :=
    F.mul_nonneg h54_nn he_zero
  have h1 : F.le (F.div (F.mul (F.embedQ (Q.mk' 54 5)) e) (F.sub F.one e))
                 (F.div (F.mul (F.embedQ (Q.mk' 54 5)) e) (F.sub F.one (F.embedQ coth_tail_e_hi))) :=
    F.div_le_div_of_nonneg_left hnum_nn hden_lo_pos hden_ge
  have h2 : F.le (F.div (F.mul (F.embedQ (Q.mk' 54 5)) e) (F.sub F.one (F.embedQ coth_tail_e_hi)))
                 (F.div (F.mul (F.embedQ (Q.mk' 54 5)) (F.embedQ coth_tail_e_hi))
                        (F.sub F.one (F.embedQ coth_tail_e_hi))) :=
    F.div_le_div_of_pos_right hnum_le hden_lo_pos
  have h3 : F.lt (F.div (F.mul (F.embedQ (Q.mk' 54 5)) (F.embedQ coth_tail_e_hi))
                        (F.sub F.one (F.embedQ coth_tail_e_hi)))
                 (F.embedQ (Q.mk' 1 1000)) := by
    have hq := F.embedQ_lt_mono coth_tail_excess_Q
    rw [F.embedQ_divPos, F.embedQ_mul, F.embedQ_sub, F.embedQ_one] at hq
    exact hq
  exact F.lt_of_le_of_lt (F.le_trans h1 h2) h3

/-!
## 2. Exact Grid-Floor Helper for Fast Multi-Mode Rational Lower Sums
-/

/-- Exact integer floor of a rational `q` to grid `1/scale`: `floor(q * scale) / scale <= q`. -/
def floorGridNum (q : Q) (scale : Nat) : Int :=
  (q.num * Int.ofNat scale) / Int.ofNat q.den

theorem floorGrid_le (q : Q) (scale : Nat) (hs : 0 < scale) :
    Q.le ⟨floorGridNum q scale, scale, hs⟩ q := by
  unfold Q.le floorGridNum
  simp only
  have hd_pos : (0 : Int) < Int.ofNat q.den := Q.ofNat_den_pos q
  have hd_ne : Int.ofNat q.den ≠ 0 := by
    intro h
    rw [h] at hd_pos
    exact Int.lt_irrefl 0 hd_pos
  have hmod : (0 : Int) ≤ (q.num * Int.ofNat scale) % Int.ofNat q.den :=
    Int.emod_nonneg _ hd_ne
  have heq : Int.ofNat q.den * ((q.num * Int.ofNat scale) / Int.ofNat q.den) +
             (q.num * Int.ofNat scale) % Int.ofNat q.den =
             q.num * Int.ofNat scale :=
    Int.mul_ediv_add_emod (q.num * Int.ofNat scale) (Int.ofNat q.den)
  rw [Int.mul_comm]
  have h1 := Int.add_le_add_left hmod (Int.ofNat q.den * ((q.num * Int.ofNat scale) / Int.ofNat q.den))
  rw [Int.add_zero, heq] at h1
  exact h1

/-!
## 3. Shared Structure & Ordered-Field Lift for Analytic 1-Trace Scalar Certificates
-/

/--
Exact rational certificate bundle for a Dirichlet (`bc = D`, Layer) row of the 1-trace proof.
Covers Row 1 (`B = 50`, unperturbed), Row 3 (`B = 8`, critical), and Row 4 (`B = 8`, certified `lbend_hi`).
-/
structure OneTraceLayerCert where
  g : Q
  a : Q
  B : Nat
  B_pos : 0 < B
  -- Target conservative thresholds
  AD_target : Q
  H0_target : Q
  J_target : Q
  prism_target : Q
  -- Enclosed k = sqrt(C + 1/20)
  k_lo : Q
  k_hi : Q
  -- Trigonometric bounds at ka_hi = k_hi * a and k_hi
  sin_ka_hi_u : Q
  cos_ka_hi_l : Q
  sin_k_hi_l : Q
  cos_k_hi_l : Q
  -- 16th-power upper chain for exp(-2*g*a) = (exp(-g*a/8))^16
  ea1 : Q
  ea2 : Q
  ea4 : Q
  ea8 : Q
  e2ga_hi : Q
  -- Derived exact rational endpoints for L = pi^2 - g^2, C = L - pi^2/2, delta = 5*pi^2/2 - L
  g_pos : Q.lt Q.zero g
  a_pos : Q.lt Q.zero a
  k_lo_pos : Q.lt Q.zero k_lo
  k_hi_pos : Q.lt Q.zero k_hi
  -- C = pi^2/2 - g^2 > 0
  hC_pos : Q.lt Q.zero (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_lo)) (Q.sq g))
  -- k^2 = pi^2/2 - g^2 + 1/20 enclosed by [k_lo^2, k_hi^2]
  hk_lo_sq : Q.le (Q.sq k_lo)
    (Q.add (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_lo)) (Q.sq g)) (Q.mk' 1 20))
  hk_hi_sq : Q.le
    (Q.add (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq g)) (Q.mk' 1 20))
    (Q.sq k_hi)
  -- Interval bounds: pi/2 < k < pi and 0 < ka < pi/2
  hk_gt_half_pi : Q.lt (Q.mul (Q.mk' 1 2) pi_hi) k_lo
  hk_lt_pi : Q.lt k_hi pi_lo
  hka_lt_half_pi : Q.lt (Q.mul k_hi a) (Q.mul (Q.mk' 1 2) pi_lo)
  -- Alternating 12/13-term trig bounds at ka_hi and k_hi
  hsin_ka_u : Q.le (sinTaylorOdd (Q.mul k_hi a)) sin_ka_hi_u
  hcos_ka_l : Q.le cos_ka_hi_l (cosTaylorEven (Q.mul k_hi a))
  hsin_k_l : Q.le sin_k_hi_l (sinTaylorEven k_hi)
  hcos_k_l : Q.le cos_k_hi_l (cosTaylorEven k_hi)
  hsin_ka_pos : (0 : Int) < sin_ka_hi_u.num
  hcos_ka_nn : Q.le Q.zero cos_ka_hi_l
  hsin_k_pos : (0 : Int) < sin_k_hi_l.num
  hcos_k_neg : Q.le cos_k_hi_l Q.zero
  -- A + D_0/3 > AD_target > 0
  hAD_target_pos : Q.lt Q.zero AD_target
  hAD_margin : Q.lt AD_target
    (Q.add (Q.divPos (Q.mul k_lo cos_ka_hi_l) sin_ka_hi_u hsin_ka_pos)
           (Q.mul (Q.mk' 1 3) (Q.divPos (Q.mul k_hi cos_k_hi_l) sin_k_hi_l hsin_k_pos)))
  -- Near-cone & critical-weight trace inequalities
  hW0_lt_m : Q.lt (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos)) (Q.mk' 1 20)
  hBa_pos : (0 : Int) < (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)).num
  ha_num_pos : (0 : Int) < a.num
  hnear_h : Q.lt
    (Q.add (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos))
           (Q.mul (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                  (Q.add (Q.divPos Q.one a ha_num_pos) Q.one)))
    (Q.sub (Q.mul (Q.mk' 5 2) (Q.sq pi_lo)) (Q.sub (Q.sq pi_hi) (Q.sq g)))
  hnear_prism : Q.lt
    (Q.add prism_target
      (Q.add (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos))
             (Q.mul (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                    (Q.add (Q.divPos (Q.ofInt 2) a ha_num_pos) sqrt2_hi))))
    (Q.sq g)
  hnear_grad : Q.lt
    (Q.mul sqrt2_hi (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos))
    Q.one
  -- 16th-power upper chain for exp(-2*g*a)
  hea1 : Q.le (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul g a))) ea1
  hea2 : Q.le (Q.sq ea1) ea2
  hea4 : Q.le (Q.sq ea2) ea4
  hea8 : Q.le (Q.sq ea4) ea8
  hea16 : Q.le (Q.sq ea8) e2ga_hi
  he2ga_lt_one : Q.lt e2ga_hi Q.one
  he2ga_den_pos : (0 : Int) < (Q.add Q.one e2ga_hi).num
  -- rho = b0/g < tanh(ga) = (1 - e^{-2ga})/(1 + e^{-2ga})
  hg_num_pos : (0 : Int) < g.num
  hrho_lt_tanh : Q.lt
    (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos) g hg_num_pos)
    (Q.divPos (Q.sub Q.one e2ga_hi) (Q.add Q.one e2ga_hi) he2ga_den_pos)
  -- H0 < H0_target and J = H0 * (1 + rho) / (1 - rho)^3 < J_target < 1
  hH0_den_pos : (0 : Int) < (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq g))).num
  hH0_lt : Q.lt
    (Q.divPos (Q.mul (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq g)) e2ga_hi)
              (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq g))) hH0_den_pos)
    H0_target
  h1mrho_pos : (0 : Int) <
    (Q.sub Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                           g hg_num_pos)).num
  h1mrho3_pos : (0 : Int) <
    (Q.pow (Q.sub Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                                  g hg_num_pos)) 3).num
  hJ_target_lt_one : Q.lt J_target Q.one
  hJ_lt : Q.lt
    (Q.mul
      (Q.divPos (Q.mul (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq g)) e2ga_hi)
                (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq g))) hH0_den_pos)
      (Q.divPos
        (Q.add Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                               g hg_num_pos))
        (Q.pow (Q.sub Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                                      g hg_num_pos)) 3)
        h1mrho3_pos))
    J_target

/-- Row 1 certificate: Layer unperturbed (`D`, `g = 31/40`, `a = 13/20`, `B = 50`). -/
def row1_layer_unpert : OneTraceLayerCert where
  g := Q.mk' 31 40
  a := Q.mk' 13 20
  B := 50
  B_pos := by decide
  AD_target := Q.mk' 43 1000
  H0_target := Q.mk' 932 1000
  J_target := Q.mk' 981 1000
  prism_target := Q.mk' 55 100
  k_lo := Q.mk' 1046921 500000
  k_hi := Q.mk' 2093843 1000000
  sin_ka_hi_u := Q.mk' 978073 1000000
  cos_ka_hi_l := Q.mk' 2082627 10000000
  sin_k_hi_l := Q.mk' 8663013 10000000
  cos_k_hi_l := Q.mk' (-2497609) 5000000
  ea1 := Q.mk' 9389729 10000000
  ea2 := Q.mk' 4408351 5000000
  ea4 := Q.mk' 485839 625000
  ea8 := Q.mk' 6042613 10000000
  e2ga_hi := Q.mk' 1825659 5000000
  g_pos := by decide
  a_pos := by decide
  k_lo_pos := by decide
  k_hi_pos := by decide
  hC_pos := by decide
  hk_lo_sq := by decide
  hk_hi_sq := by decide
  hk_gt_half_pi := by decide
  hk_lt_pi := by decide
  hka_lt_half_pi := by decide
  hsin_ka_u := by decide
  hcos_ka_l := by decide
  hsin_k_l := by decide
  hcos_k_l := by decide
  hsin_ka_pos := by decide
  hcos_ka_nn := by decide
  hsin_k_pos := by decide
  hcos_k_neg := by decide
  hAD_target_pos := by decide
  hAD_margin := by decide
  hW0_lt_m := by decide
  hBa_pos := by decide
  ha_num_pos := by decide
  hnear_h := by decide
  hnear_prism := by decide
  hnear_grad := by decide
  hea1 := by decide
  hea2 := by decide
  hea4 := by decide
  hea8 := by decide
  hea16 := by decide
  he2ga_lt_one := by decide
  he2ga_den_pos := by decide
  hg_num_pos := by decide
  hrho_lt_tanh := by decide
  hH0_den_pos := by decide
  hH0_lt := by decide
  h1mrho_pos := by decide
  h1mrho3_pos := by decide
  hJ_target_lt_one := by decide
  hJ_lt := by decide

/-- Row 3 certificate: Layer critical (`D`, `g = 33/40`, `a = 33/50`, `B = 8`). -/
def row3_layer_crit : OneTraceLayerCert where
  g := Q.mk' 33 40
  a := Q.mk' 33 50
  B := 8
  B_pos := by decide
  AD_target := Q.mk' 42 1000
  H0_target := Q.mk' 744 1000
  J_target := Q.mk' 990 1000
  prism_target := Q.mk' 41 100
  k_lo := Q.mk' 2074651 1000000
  k_hi := Q.mk' 518663 250000
  sin_ka_hi_u := Q.mk' 9797623 10000000
  cos_ka_hi_l := Q.mk' 1000823 5000000
  sin_k_hi_l := Q.mk' 350291 400000
  cos_k_hi_l := Q.mk' (-4828057) 10000000
  ea1 := Q.mk' 9342021 10000000
  ea2 := Q.mk' 1090917 1250000
  ea4 := Q.mk' 11901 15625
  ea8 := Q.mk' 5801321 10000000
  e2ga_hi := Q.mk' 3365533 10000000
  g_pos := by decide
  a_pos := by decide
  k_lo_pos := by decide
  k_hi_pos := by decide
  hC_pos := by decide
  hk_lo_sq := by decide
  hk_hi_sq := by decide
  hk_gt_half_pi := by decide
  hk_lt_pi := by decide
  hka_lt_half_pi := by decide
  hsin_ka_u := by decide
  hcos_ka_l := by decide
  hsin_k_l := by decide
  hcos_k_l := by decide
  hsin_ka_pos := by decide
  hcos_ka_nn := by decide
  hsin_k_pos := by decide
  hcos_k_neg := by decide
  hAD_target_pos := by decide
  hAD_margin := by decide
  hW0_lt_m := by decide
  hBa_pos := by decide
  ha_num_pos := by decide
  hnear_h := by decide
  hnear_prism := by decide
  hnear_grad := by decide
  hea1 := by decide
  hea2 := by decide
  hea4 := by decide
  hea8 := by decide
  hea16 := by decide
  he2ga_lt_one := by decide
  he2ga_den_pos := by decide
  hg_num_pos := by decide
  hrho_lt_tanh := by decide
  hH0_den_pos := by decide
  hH0_lt := by decide
  h1mrho_pos := by decide
  h1mrho3_pos := by decide
  hJ_target_lt_one := by decide
  hJ_lt := by decide

/-- Row 4 certificate: Layer comparison using certified `lbend_hi = 9.17005250` (`D`, `g = 209/250`, `a = 13/20`, `B = 8`). -/
def row4_layer_cert : OneTraceLayerCert where
  g := Q.mk' 209 250
  a := Q.mk' 13 20
  B := 8
  B_pos := by decide
  AD_target := Q.mk' 97 1000
  H0_target := Q.mk' 723 1000
  J_target := Q.mk' 959 1000
  prism_target := Q.mk' 43 100
  k_lo := Q.mk' 2070243 1000000
  k_hi := Q.mk' 517561 250000
  sin_ka_hi_u := Q.mk' 4873817 5000000
  cos_ka_hi_l := Q.mk' 446481 2000000
  sin_k_hi_l := Q.mk' 2194613 2500000
  cos_k_hi_l := Q.mk' (-2394767) 5000000
  ea1 := Q.mk' 4671653 5000000
  ea2 := Q.mk' 8729737 10000000
  ea4 := Q.mk' 7620831 10000000
  ea8 := Q.mk' 5807707 10000000
  e2ga_hi := Q.mk' 3372947 10000000
  g_pos := by decide
  a_pos := by decide
  k_lo_pos := by decide
  k_hi_pos := by decide
  hC_pos := by decide
  hk_lo_sq := by decide
  hk_hi_sq := by decide
  hk_gt_half_pi := by decide
  hk_lt_pi := by decide
  hka_lt_half_pi := by decide
  hsin_ka_u := by decide
  hcos_ka_l := by decide
  hsin_k_l := by decide
  hcos_k_l := by decide
  hsin_ka_pos := by decide
  hcos_ka_nn := by decide
  hsin_k_pos := by decide
  hcos_k_neg := by decide
  hAD_target_pos := by decide
  hAD_margin := by decide
  hW0_lt_m := by decide
  hBa_pos := by decide
  ha_num_pos := by decide
  hnear_h := by decide
  hnear_prism := by decide
  hnear_grad := by decide
  hea1 := by decide
  hea2 := by decide
  hea4 := by decide
  hea8 := by decide
  hea16 := by decide
  he2ga_lt_one := by decide
  he2ga_den_pos := by decide
  hg_num_pos := by decide
  hrho_lt_tanh := by decide
  hH0_den_pos := by decide
  hH0_lt := by decide
  h1mrho_pos := by decide
  h1mrho3_pos := by decide
  hJ_target_lt_one := by decide
  hJ_lt := by decide

/-- Exact rational verification that certified `lbend_hi = 9.17005250 < pi^2 - (209/250)^2` for Row 4. -/
theorem row4_lbend_hi_lt_Etr :
    Q.lt lbend_hi (Q.sub (Q.sq pi_lo) (Q.sq row4_layer_cert.g)) := by decide

/--
Exact rational certificate bundle for the Neumann (`bc = N`, Cross) Row 2 (`g = 43/50`, `a = 2/5`, `B = 8`),
including the coordinate-odd margin `1 - (L + W_0)/(pi/2)^2 - 1/(2*B) > 23566/100000 > 0`.
-/
structure OneTraceCrossCert where
  g : Q
  a : Q
  B : Nat
  B_pos : 0 < B
  AD_target : Q
  H0_target : Q
  J_target : Q
  odd_target : Q
  prism_target : Q
  k_lo : Q
  k_hi : Q
  sin_ka_hi_u : Q
  cos_ka_hi_l : Q
  sin_k_hi_u : Q
  cos_k_hi_l : Q
  ea1 : Q
  ea2 : Q
  ea4 : Q
  ea8 : Q
  e2ga_hi : Q
  g_pos : Q.lt Q.zero g
  a_pos : Q.lt Q.zero a
  k_lo_pos : Q.lt Q.zero k_lo
  k_hi_pos : Q.lt Q.zero k_hi
  -- For N: p = pi/2, nu = 0, nu' = pi^2, C = L = (pi/2)^2 - g^2
  hC_pos : Q.lt Q.zero (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)) (Q.sq g))
  hk_lo_sq : Q.le (Q.sq k_lo)
    (Q.add (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)) (Q.sq g)) (Q.mk' 1 20))
  hk_hi_sq : Q.le
    (Q.add (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq g)) (Q.mk' 1 20))
    (Q.sq k_hi)
  hk_lt_half_pi : Q.lt k_hi (Q.mul (Q.mk' 1 2) pi_lo)
  hka_lt_half_pi : Q.lt (Q.mul k_hi a) (Q.mul (Q.mk' 1 2) pi_lo)
  -- Alternating 12/13-term trig bounds at ka_hi and k_hi
  hsin_ka_u : Q.le (sinTaylorOdd (Q.mul k_hi a)) sin_ka_hi_u
  hcos_ka_l : Q.le cos_ka_hi_l (cosTaylorEven (Q.mul k_hi a))
  hsin_k_u : Q.le (sinTaylorOdd k_hi) sin_k_hi_u
  hcos_k_l : Q.le cos_k_hi_l (cosTaylorEven k_hi)
  hsin_ka_pos : (0 : Int) < sin_ka_hi_u.num
  hcos_ka_nn : Q.le Q.zero cos_ka_hi_l
  hsin_k_nn : Q.le Q.zero sin_k_hi_u
  hcos_k_pos : (0 : Int) < cos_k_hi_l.num
  -- A + D_0/3 = k*cot(ka) - (1/3)*k*tan(k) > AD_target > 0
  hAD_target_pos : Q.lt Q.zero AD_target
  hAD_margin : Q.lt AD_target
    (Q.sub (Q.divPos (Q.mul k_lo cos_ka_hi_l) sin_ka_hi_u hsin_ka_pos)
           (Q.mul (Q.mk' 1 3) (Q.divPos (Q.mul k_hi sin_k_hi_u) cos_k_hi_l hcos_k_pos)))
  -- Near-cone & critical-weight trace inequalities
  hW0_lt_m : Q.lt (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos)) (Q.mk' 1 20)
  hBa_pos : (0 : Int) < (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)).num
  ha_num_pos : (0 : Int) < a.num
  hnear_h : Q.lt
    (Q.add (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos))
           (Q.mul (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                  (Q.add (Q.divPos Q.one a ha_num_pos) Q.one)))
    (Q.sub (Q.sq pi_lo) (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq g)))
  hnear_prism : Q.lt
    (Q.add prism_target
      (Q.add (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos))
             (Q.mul (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                    (Q.add (Q.divPos (Q.ofInt 2) a ha_num_pos) sqrt2_hi))))
    (Q.sq g)
  hnear_grad : Q.lt
    (Q.mul sqrt2_hi (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos))
    Q.one
  -- 16th-power upper chain for exp(-2*g*a)
  hea1 : Q.le (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul g a))) ea1
  hea2 : Q.le (Q.sq ea1) ea2
  hea4 : Q.le (Q.sq ea2) ea4
  hea8 : Q.le (Q.sq ea4) ea8
  hea16 : Q.le (Q.sq ea8) e2ga_hi
  he2ga_lt_one : Q.lt e2ga_hi Q.one
  he2ga_den_pos : (0 : Int) < (Q.add Q.one e2ga_hi).num
  -- rho < tanh(ga)
  hg_num_pos : (0 : Int) < g.num
  hrho_lt_tanh : Q.lt
    (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos) g hg_num_pos)
    (Q.divPos (Q.sub Q.one e2ga_hi) (Q.add Q.one e2ga_hi) he2ga_den_pos)
  -- H0 < H0_target and J < J_target < 1
  hH0_den_pos : (0 : Int) < (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq g))).num
  hH0_lt : Q.lt
    (Q.divPos (Q.mul (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq g)) e2ga_hi)
              (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq g))) hH0_den_pos)
    H0_target
  h1mrho_pos : (0 : Int) <
    (Q.sub Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                           g hg_num_pos)).num
  h1mrho3_pos : (0 : Int) <
    (Q.pow (Q.sub Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                                  g hg_num_pos)) 3).num
  hJ_target_lt_one : Q.lt J_target Q.one
  hJ_lt : Q.lt
    (Q.mul
      (Q.divPos (Q.mul (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq g)) e2ga_hi)
                (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq g))) hH0_den_pos)
      (Q.divPos
        (Q.add Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                               g hg_num_pos))
        (Q.pow (Q.sub Q.one (Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat B) a)) hBa_pos)
                                      g hg_num_pos)) 3)
        h1mrho3_pos))
    J_target
  -- Coordinate-odd margin: 1 - (L + W_0)/(pi/2)^2 - 1/(2*B) > odd_target > 0
  hp2_lo_pos : (0 : Int) < (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)).num
  hodd_target_pos : Q.lt Q.zero odd_target
  hodd_margin : Q.lt odd_target
    (Q.sub (Q.sub Q.one
      (Q.divPos (Q.add (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq g))
                       (Q.mk' 1 (4 * B * B) (Nat.mul_pos (Nat.mul_pos (by decide) B_pos) B_pos)))
                (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)) hp2_lo_pos))
      (Q.mk' 1 (2 * B) (Nat.mul_pos (by decide) B_pos)))

/-- Row 2 certificate: Cross critical (`N`, `g = 43/50`, `a = 2/5`, `B = 8`). -/
def row2_cross_crit : OneTraceCrossCert where
  g := Q.mk' 43 50
  a := Q.mk' 2 5
  B := 8
  B_pos := by decide
  AD_target := Q.mk' 421 1000
  H0_target := Q.mk' 416 1000
  J_target := Q.mk' 551 1000
  odd_target := Q.mk' 23566 100000
  prism_target := Q.mk' 35 100
  k_lo := Q.mk' 666671 500000
  k_hi := Q.mk' 1333343 1000000
  sin_ka_hi_u := Q.mk' 5084099 10000000
  cos_ka_hi_l := Q.mk' 538197 625000
  sin_k_hi_u := Q.mk' 4859701 5000000
  cos_k_hi_l := Q.mk' 2352281 10000000
  ea1 := Q.mk' 4789557 5000000
  ea2 := Q.mk' 9175943 10000000
  ea4 := Q.mk' 8419793 10000000
  ea8 := Q.mk' 1772323 2500000
  e2ga_hi := Q.mk' 5025807 10000000
  g_pos := by decide
  a_pos := by decide
  k_lo_pos := by decide
  k_hi_pos := by decide
  hC_pos := by decide
  hk_lo_sq := by decide
  hk_hi_sq := by decide
  hk_lt_half_pi := by decide
  hka_lt_half_pi := by decide
  hsin_ka_u := by decide
  hcos_ka_l := by decide
  hsin_k_u := by decide
  hcos_k_l := by decide
  hsin_ka_pos := by decide
  hcos_ka_nn := by decide
  hsin_k_nn := by decide
  hcos_k_pos := by decide
  hAD_target_pos := by decide
  hAD_margin := by decide
  hW0_lt_m := by decide
  hBa_pos := by decide
  ha_num_pos := by decide
  hnear_h := by decide
  hnear_prism := by decide
  hnear_grad := by decide
  hea1 := by decide
  hea2 := by decide
  hea4 := by decide
  hea8 := by decide
  hea16 := by decide
  he2ga_lt_one := by decide
  he2ga_den_pos := by decide
  hg_num_pos := by decide
  hrho_lt_tanh := by decide
  hH0_den_pos := by decide
  hH0_lt := by decide
  h1mrho_pos := by decide
  h1mrho3_pos := by decide
  hJ_target_lt_one := by decide
  hJ_lt := by decide
  hp2_lo_pos := by decide
  hodd_target_pos := by decide
  hodd_margin := by decide

/-!
## 4. Planar Trial Energy Certificates (`P < 0`) for Rows 1, 2, and 3
-/

-- Row 1 (Layer unperturbed, g = 31/40, 2-mode trial b = (1, -1/10)): P < -16/1000 < 0
def row1_eg1 : Q := Q.mk' 1815339 2000000
def row1_eg2 : Q := Q.mk' 102983 125000
def row1_eg4 : Q := Q.mk' 6787519 10000000
def row1_eg8 : Q := Q.mk' 2303521 5000000
def row1_e2g_hi : Q := Q.mk' 530621 2500000
def row1_gam2_lo : Q := Q.mk' 5496311 1000000
def row1_gam2_hi : Q := Q.mk' 687039 125000

theorem row1_heg1 : Q.le (expNegTaylor6 (Q.mk' 31 320)) row1_eg1 := by decide
theorem row1_heg2 : Q.le (Q.sq row1_eg1) row1_eg2 := by decide
theorem row1_heg4 : Q.le (Q.sq row1_eg2) row1_eg4 := by decide
theorem row1_heg8 : Q.le (Q.sq row1_eg4) row1_eg8 := by decide
theorem row1_heg16 : Q.le (Q.sq row1_eg8) row1_e2g_hi := by decide
theorem row1_gam2_gt_54_10 : Q.lt (Q.mk' 54 10) row1_gam2_lo := by decide
theorem row1_gam2_lo_sq :
    Q.le (Q.sq row1_gam2_lo)
      (Q.sub (Q.mul (Q.ofInt 4) (Q.sq pi_lo)) (Q.sub (Q.sq pi_hi) (Q.sq (Q.mk' 31 40)))) := by decide
theorem row1_gam2_hi_sq :
    Q.le (Q.sub (Q.mul (Q.ofInt 4) (Q.sq pi_hi)) (Q.sub (Q.sq pi_lo) (Q.sq (Q.mk' 31 40))))
      (Q.sq row1_gam2_hi) := by decide

/-- Exact rational upper bound on Row 1 planar trial energy `P` (using 2-mode grid-floored lower sum). -/
def row1_L_lo : Q := Q.sub (Q.sq pi_lo) (Q.sq (Q.mk' 31 40))

def row1_term1_hi : Q :=
  let g := Q.mk' 31 40
  let h1_hi := Q.divPos (Q.mul g (Q.add Q.one row1_e2g_hi))
                        (Q.sub Q.one row1_e2g_hi) (by decide)
  let t1 := Q.add g h1_hi
  let t2 := Q.mul (Q.sq (Q.mk' (-1) 10)) (Q.add row1_gam2_hi (Q.add row1_gam2_hi (Q.mk' 1 1000)))
  Q.add t1 t2

def row1_term2_lo : Q :=
  let den11 := Q.sub (Q.mul (Q.ofInt 2) (Q.sq pi_hi)) row1_L_lo
  let den12 := Q.sub (Q.mul (Q.ofInt 5) (Q.sq pi_hi)) row1_L_lo
  let den22 := Q.sub (Q.mul (Q.ofInt 8) (Q.sq pi_hi)) row1_L_lo
  let s11 := floorGridNum (Q.divPos (Q.mul (Q.ofInt 2) (Q.sq pi_lo)) den11 (by decide)) 10000000
  let s12 := floorGridNum (Q.divPos (Q.mul (Q.mk' 2 5) (Q.sq pi_lo)) den12 (by decide)) 10000000
  let s22 := floorGridNum (Q.divPos (Q.mul (Q.mk' 2 25) (Q.sq pi_lo)) den22 (by decide)) 10000000
  ⟨s11 + s12 + s12 + s22, 10000000, by decide⟩

theorem row1_P_lt_neg_16e3 :
    Q.lt (Q.sub row1_term1_hi row1_term2_lo) (Q.mk' (-16) 1000) := by decide

-- Row 2 (Cross critical, g = 43/50, 1-mode trial b = (1)): P < -79/1000 < 0
def row2_eg1 : Q := Q.mk' 1796153 2000000
def row2_eg2 : Q := Q.mk' 8065413 10000000
def row2_eg4 : Q := Q.mk' 50821 78125
def row2_eg8 : Q := Q.mk' 66119 156250
def row2_e2g_lo : Q := Q.mk' 1790657 10000000

theorem row2_heg1 : Q.le row2_eg1 (expNegTaylor5 (Q.mk' 43 400)) := by decide
theorem row2_heg2 : Q.le row2_eg2 (Q.sq row2_eg1) := by decide
theorem row2_heg4 : Q.le row2_eg4 (Q.sq row2_eg2) := by decide
theorem row2_heg8 : Q.le row2_eg8 (Q.sq row2_eg4) := by decide
theorem row2_heg16 : Q.le row2_e2g_lo (Q.sq row2_eg8) := by decide

def row2_term1_hi : Q :=
  let g := Q.mk' 43 50
  let h1_hi := Q.divPos (Q.mul g (Q.sub Q.one row2_e2g_lo))
                        (Q.add Q.one row2_e2g_lo) (by decide)
  Q.add g h1_hi

def row2_term2_lo : Q :=
  let L_lo := Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)) (Q.sq (Q.mk' 43 50))
  let num := Q.mul (Q.mk' 1 2) (Q.sq pi_lo)
  let den := Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) L_lo
  Q.divPos num den (by decide)

theorem row2_P_lt_neg_79e3 :
    Q.lt (Q.sub row2_term1_hi row2_term2_lo) (Q.mk' (-79) 1000) := by decide

-- Row 3 (Layer critical, g = 33/40, 8-mode trial): P < -2/1000 < 0
def row3_eg1 : Q := Q.mk' 9020143 10000000
def row3_eg2 : Q := Q.mk' 4068149 5000000
def row3_eg4 : Q := Q.mk' 1323987 2000000
def row3_eg8 : Q := Q.mk' 2191177 5000000
def row3_e2g_hi : Q := Q.mk' 1920503 10000000

theorem row3_heg1 : Q.le (expNegTaylor6 (Q.mk' 33 320)) row3_eg1 := by decide
theorem row3_heg2 : Q.le (Q.sq row3_eg1) row3_eg2 := by decide
theorem row3_heg4 : Q.le (Q.sq row3_eg2) row3_eg4 := by decide
theorem row3_heg8 : Q.le (Q.sq row3_eg4) row3_eg8 := by decide
theorem row3_heg16 : Q.le (Q.sq row3_eg8) row3_e2g_hi := by decide

/-- Magnitudes `1000 * |b_i|` for the 8-mode Row 3 trial (`b_i = (-1)^{i-1} * m_i / 1000`). -/
def row3_b_mag : Nat → Nat
  | 1 => 1000
  | 2 => 110
  | 3 => 50
  | 4 => 29
  | 5 => 20
  | 6 => 14
  | 7 => 11
  | 8 => 8
  | _ => 0

/-- Certified rational lower bounds on `gamma_i = sqrt((i*pi)^2 - L)` for `i = 2..8`. -/
def row3_gam_lo : Nat → Q
  | 2 => Q.mk' 171987 31250
  | 3 => Q.mk' 4461991 500000
  | 4 => Q.mk' 12195273 1000000
  | 5 => Q.mk' 15412693 1000000
  | 6 => Q.mk' 9302107 500000
  | 7 => Q.mk' 10890611 500000
  | 8 => Q.mk' 12474631 500000
  | _ => Q.zero

def row3_gam_hi : Nat → Q
  | 2 => Q.mk' 1100717 200000
  | 3 => Q.mk' 8923983 1000000
  | 4 => Q.mk' 6097637 500000
  | 5 => Q.mk' 7706347 500000
  | 6 => Q.mk' 3720843 200000
  | 7 => Q.mk' 21781223 1000000
  | 8 => Q.mk' 24949263 1000000
  | _ => Q.zero

def row3_L_lo : Q := Q.sub (Q.sq pi_lo) (Q.sq (Q.mk' 33 40))
def row3_L_hi : Q := Q.sub (Q.sq pi_hi) (Q.sq (Q.mk' 33 40))

/-- Kernel-checked enclosure of all 7 excited decay rates `gamma_2 .. gamma_8` and `gamma_i > 5.4`. -/
theorem row3_gammas_enclosed :
    (∀ i ∈ [2, 3, 4, 5, 6, 7, 8],
      Q.lt (Q.mk' 54 10) (row3_gam_lo i) ∧
      Q.le (Q.sq (row3_gam_lo i)) (Q.sub (Q.mul (Q.ofNat (i * i)) (Q.sq pi_lo)) row3_L_hi) ∧
      Q.le (Q.sub (Q.mul (Q.ofNat (i * i)) (Q.sq pi_hi)) row3_L_lo) (Q.sq (row3_gam_hi i))) := by
  decide

/-- Ceiling to grid `1/scale`: `q <= ceilGrid(q, scale)`. -/
def ceilGridNum (q : Q) (scale : Nat) : Int :=
  (q.num * Int.ofNat scale + Int.ofNat q.den - 1) / Int.ofNat q.den

def row3_mode_diag_hi (i : Nat) : Int :=
  let bi := Q.mk' (Int.ofNat (row3_b_mag i)) 1000
  let bi2 := Q.sq bi
  if i = 1 then
    let g := Q.mk' 33 40
    let h1 := Q.divPos (Q.mul g (Q.add Q.one row3_e2g_hi)) (Q.sub Q.one row3_e2g_hi) (by decide)
    ceilGridNum (Q.mul bi2 (Q.add g h1)) 10000000
  else
    let gh := row3_gam_hi i
    ceilGridNum (Q.mul bi2 (Q.add gh (Q.add gh (Q.mk' 1 1000)))) 10000000

def row3_term1_hi : Q :=
  let s := [1, 2, 3, 4, 5, 6, 7, 8].foldl (fun acc i => acc + row3_mode_diag_hi i) 0
  ⟨s, 10000000, by decide⟩

def row3_pair_lo (i j : Nat) : Int :=
  let coeff := Q.mk' (Int.ofNat (2 * row3_b_mag i * row3_b_mag j * i * j)) 1000000
  let num := Q.mul coeff (Q.sq pi_lo)
  let den := Q.sub (Q.mul (Q.ofNat (i * i + j * j)) (Q.sq pi_hi)) row3_L_lo
  if h : (0 : Int) < den.num then
    floorGridNum (Q.divPos num den h) 10000000
  else
    0

def row3_term2_lo : Q :=
  let idxs := [1, 2, 3, 4, 5, 6, 7, 8]
  let s := idxs.foldl (fun acc i =>
    idxs.foldl (fun acc2 j => acc2 + row3_pair_lo i j) acc) 0
  ⟨s, 10000000, by decide⟩

theorem row3_P_lt_neg_2e3 :
    Q.lt (Q.sub row3_term1_hi row3_term2_lo) (Q.mk' (-2) 1000) := by decide

/-!
## 5. Section 7 Finite-Truncation Coercivity Rational Checks
-/

-- Layer T = 3: 2 * (919/100) * 16 * exp(-99/20) < pi^2/4 - 1/4
def sec7_layer_u1 : Q := Q.mk' 458691 625000
def sec7_layer_u2 : Q := Q.mk' 215447 400000
def sec7_layer_u4 : Q := Q.mk' 2901089 10000000
def sec7_layer_u8 : Q := Q.mk' 26301 312500
def sec7_layer_e_hi : Q := Q.mk' 14167 2000000

theorem sec7_layer_hu1 : Q.le (expNegTaylor6 (Q.mk' 99 320)) sec7_layer_u1 := by decide
theorem sec7_layer_hu2 : Q.le (Q.sq sec7_layer_u1) sec7_layer_u2 := by decide
theorem sec7_layer_hu4 : Q.le (Q.sq sec7_layer_u2) sec7_layer_u4 := by decide
theorem sec7_layer_hu8 : Q.le (Q.sq sec7_layer_u4) sec7_layer_u8 := by decide
theorem sec7_layer_hu16 : Q.le (Q.sq sec7_layer_u8) sec7_layer_e_hi := by decide
theorem sec7_layer_trunc_Q :
    Q.lt (Q.mul (Q.mul (Q.ofInt 2) (Q.mul (Q.mk' 919 100) (Q.ofInt 16))) sec7_layer_e_hi)
         (Q.sub (Q.mul (Q.mk' 1 4) (Q.sq pi_lo)) (Q.mk' 1 4)) := by decide

/-- Section 7 Layer `T = 3` finite-truncation coercivity inequality in any `OrderedField R`. -/
theorem sec7_layer_truncation_coercivity {R : Type} (F : OrderedField R) {pi e16 : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (he_nn : F.le F.zero e16)
    (he_hi : F.le e16 (F.embedQ (expNegTaylor6 (Q.mk' 99 320)))) :
    let e := F.sq (F.sq (F.sq (F.sq e16)))
    F.lt (F.mul (F.mul (F.embedNat 2) (F.mul (F.embedQ (Q.mk' 919 100)) (F.embedNat 16))) e)
         (F.sub (F.mul (F.embedQ (Q.mk' 1 4)) (F.sq pi)) (F.embedQ (Q.mk' 1 4))) := by
  intro e
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have he_le : F.le e (F.embedQ sec7_layer_e_hi) := by
    apply F.pow16_le_of_chain he_nn (F.le_trans he_hi (F.embedQ_le_mono sec7_layer_hu1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_layer_hu2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_layer_hu4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_layer_hu8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_layer_hu16
  have hc_nn : F.le F.zero (F.mul (F.embedNat 2) (F.mul (F.embedQ (Q.mk' 919 100)) (F.embedNat 16))) := by
    apply F.mul_nonneg (F.embedNat_nonneg 2)
    apply F.mul_nonneg _ (F.embedNat_nonneg 16)
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hlhs := F.mul_le_mul_of_nonneg_left he_le hc_nn
  have hmid := F.embedQ_lt_mono sec7_layer_trunc_Q
  rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt, F.embedQ_ofInt,
      F.embedQ_sub, F.embedQ_mul] at hmid
  have hq_nn : F.le F.zero (F.embedQ (Q.mk' 1 4)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hrhs : F.le (F.sub (F.mul (F.embedQ (Q.mk' 1 4)) (F.embedQ (Q.sq pi_lo))) (F.embedQ (Q.mk' 1 4)))
                   (F.sub (F.mul (F.embedQ (Q.mk' 1 4)) (F.sq pi)) (F.embedQ (Q.mk' 1 4))) :=
    F.sub_le_sub (F.mul_le_mul_of_nonneg_left hpi2.1 hq_nn) (F.le_refl _)
  exact F.lt_of_le_of_lt hlhs (F.lt_of_lt_of_le hmid hrhs)

-- Cross T = 6: 2 * (1728/1000) * exp(-258/25) < 1 / (8 * 14^2)
def sec7_cross_u1 : Q := Q.mk' 5246711 10000000
def sec7_cross_u2 : Q := Q.mk' 1376399 5000000
def sec7_cross_u4 : Q := Q.mk' 75779 1000000
def sec7_cross_u8 : Q := Q.mk' 2297 400000
def sec7_cross_e_hi : Q := Q.mk' 1649 50000000

theorem sec7_cross_hu1 : Q.le (expNegTaylor6 (Q.mk' 129 200)) sec7_cross_u1 := by decide
theorem sec7_cross_hu2 : Q.le (Q.sq sec7_cross_u1) sec7_cross_u2 := by decide
theorem sec7_cross_hu4 : Q.le (Q.sq sec7_cross_u2) sec7_cross_u4 := by decide
theorem sec7_cross_hu8 : Q.le (Q.sq sec7_cross_u4) sec7_cross_u8 := by decide
theorem sec7_cross_hu16 : Q.le (Q.sq sec7_cross_u8) sec7_cross_e_hi := by decide
theorem sec7_cross_trunc_Q :
    Q.lt (Q.mul (Q.mul (Q.ofInt 2) (Q.mk' 1728 1000)) sec7_cross_e_hi)
         (Q.mk' 1 1568) := by decide

/-- Section 7 Cross `T = 6` finite-truncation coercivity inequality in any `OrderedField R`. -/
theorem sec7_cross_truncation_coercivity {R : Type} (F : OrderedField R) {e16 : R}
    (he_nn : F.le F.zero e16)
    (he_hi : F.le e16 (F.embedQ (expNegTaylor6 (Q.mk' 129 200)))) :
    let e := F.sq (F.sq (F.sq (F.sq e16)))
    F.lt (F.mul (F.mul (F.embedNat 2) (F.embedQ (Q.mk' 1728 1000))) e)
         (F.embedQ (Q.mk' 1 1568)) := by
  intro e
  have he_le : F.le e (F.embedQ sec7_cross_e_hi) := by
    apply F.pow16_le_of_chain he_nn (F.le_trans he_hi (F.embedQ_le_mono sec7_cross_hu1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_cross_hu2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_cross_hu4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_cross_hu8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono sec7_cross_hu16
  have hc_nn : F.le F.zero (F.mul (F.embedNat 2) (F.embedQ (Q.mk' 1728 1000))) := by
    apply F.mul_nonneg (F.embedNat_nonneg 2)
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hlhs := F.mul_le_mul_of_nonneg_left he_le hc_nn
  have hmid := F.embedQ_lt_mono sec7_cross_trunc_Q
  rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at hmid
  exact F.lt_of_le_of_lt hlhs hmid

/-!
## 6. Ordered-Field Lift of Row 1, Row 2, Row 3, and Row 4 One-Trace Certificates
-/

/--
**Layer 1-Trace Scalar Lift (`Row 1`, `Row 3`, & `Row 4`) in Any Ordered Field:**
Given `T : OneTraceLayerCert` and ordered-field quantities `pi, s2, k, e16, A, D0` satisfying
the supplied defining equations and alternating Taylor/trig hypotheses, returns the conjuncts:
1. `0 < C`, `k < pi`, `k*a < pi/2`,
2. `0 < AD_target < A + D0/3`,
3. `rho < tanh(g*a)`,
4. `H0 < H0_target` and `J < J_target < 1`.
(The purely rational certificate bounds `W0 < 1/20` and near-prism margins are proved in the
bundle fields `T.hW0_lt_m` and `T.hnear_prism`.)
-/
theorem certify_one_trace_layer {R : Type} (F : OrderedField R) (T : OneTraceLayerCert)
    {pi s2 k e16 A D0 : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hs2_nn : F.le F.zero s2) (hs2_sq : F.sq s2 = F.embedNat 2)
    (hk_nn : F.le F.zero k)
    (hk_sq : F.sq k = F.add (F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
                                   (F.sq (F.embedQ T.g)))
                            (F.embedQ (Q.mk' 1 20)))
    -- Monotonicity + Taylor bounds for A = k*cot(ka) and D0 = k*cot(k)
    (hA_lb : F.le (F.div (F.mul (F.embedQ T.k_lo) (F.embedQ T.cos_ka_hi_l))
                         (F.embedQ T.sin_ka_hi_u)) A)
    (hD0_lb : F.le (F.div (F.mul (F.embedQ T.k_hi) (F.embedQ T.cos_k_hi_l))
                          (F.embedQ T.sin_k_hi_l)) D0)
    -- 16th-power Taylor upper bound on e16 = exp(-g*a/8)
    (he_nn : F.le F.zero e16)
    (he_hi : F.le e16 (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul T.g T.a))))) :
    let C := F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi)) (F.sq (F.embedQ T.g))
    let b0 := F.div F.one (F.mul (F.embedNat 2) (F.add (F.embedNat T.B) (F.embedQ T.a)))
    let rho := F.div b0 (F.embedQ T.g)
    let e2ga := F.sq (F.sq (F.sq (F.sq e16)))
    let tanh_ga := F.div (F.sub F.one e2ga) (F.add F.one e2ga)
    let H0 := F.div (F.mul C e2ga) (F.mul (F.embedNat 2) (F.mul s2 (F.sq (F.embedQ T.g))))
    let J := F.mul H0 (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3))
    F.lt F.zero C ∧
    F.lt k pi ∧
    F.lt (F.mul k (F.embedQ T.a)) (F.mul (F.embedQ (Q.mk' 1 2)) pi) ∧
    (F.lt F.zero (F.embedQ T.AD_target) ∧
     F.lt (F.embedQ T.AD_target) (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0))) ∧
    F.lt rho tanh_ga ∧
    F.lt H0 (F.embedQ T.H0_target) ∧
    (F.lt J (F.embedQ T.J_target) ∧ F.lt (F.embedQ T.J_target) F.one) := by
  intro C b0 rho e2ga tanh_ga H0 J
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hs2 := sqrt2_enclosure F hs2_nn hs2_sq
  have hhalf_nn : F.le F.zero (F.embedQ (Q.mk' 1 2)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hthird_nn : F.le F.zero (F.embedQ (Q.mk' 1 3)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  -- Bounds on C
  have hC_lo : F.le (F.embedQ (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_lo)) (Q.sq T.g))) C := by
    rw [F.embedQ_sub, F.embedQ_mul, F.embedQ_sq T.g]
    exact F.sub_le_sub (F.mul_le_mul_of_nonneg_left hpi2.1 hhalf_nn) (F.le_refl _)
  have hC_hi : F.le C (F.embedQ (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq T.g))) := by
    rw [F.embedQ_sub, F.embedQ_mul, F.embedQ_sq T.g]
    exact F.sub_le_sub (F.mul_le_mul_of_nonneg_left hpi2.2 hhalf_nn) (F.le_refl _)
  have hC_pos : F.lt F.zero C := by
    have h0 : F.lt F.zero (F.embedQ (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_lo)) (Q.sq T.g))) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.hC_pos
    exact F.lt_of_lt_of_le h0 hC_lo
  -- Enclosure of k <= k_hi
  have hk_hi : F.le k (F.embedQ T.k_hi) := by
    have hkhi_nn : F.le F.zero (F.embedQ T.k_hi) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt T.k_hi_pos)
    apply F.le_of_sq_le_sq_of_nonneg hk_nn hkhi_nn
    rw [hk_sq, ← F.embedQ_sq T.k_hi]
    have h1 := F.embedQ_le_mono T.hk_hi_sq
    rw [F.embedQ_add] at h1
    exact F.le_trans (F.add_le_add_right hC_hi _) h1
  have hk_lt_pi : F.lt k pi :=
    F.lt_of_le_of_lt hk_hi (F.lt_of_lt_of_le (F.embedQ_lt_mono T.hk_lt_pi) hpi_lo)
  have ha_nn : F.le F.zero (F.embedQ T.a) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt T.a_pos)
  have hka_lt : F.lt (F.mul k (F.embedQ T.a)) (F.mul (F.embedQ (Q.mk' 1 2)) pi) := by
    have h1 : F.le (F.mul k (F.embedQ T.a)) (F.embedQ (Q.mul T.k_hi T.a)) := by
      rw [F.embedQ_mul]; exact F.mul_le_mul_of_nonneg_right hk_hi ha_nn
    have h2 : F.lt (F.embedQ (Q.mul T.k_hi T.a)) (F.embedQ (Q.mul (Q.mk' 1 2) pi_lo)) :=
      F.embedQ_lt_mono T.hka_lt_half_pi
    rw [F.embedQ_mul (Q.mk' 1 2) pi_lo] at h2
    exact F.lt_of_le_of_lt h1
      (F.lt_of_lt_of_le h2 (F.mul_le_mul_of_nonneg_left hpi_lo hhalf_nn))
  -- A + D_0/3 > AD_target > 0
  have hAD_pos : F.lt F.zero (F.embedQ T.AD_target) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.hAD_target_pos
  have hAD_gt : F.lt (F.embedQ T.AD_target) (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0)) := by
    have hq := F.embedQ_lt_mono T.hAD_margin
    rw [F.embedQ_add, F.embedQ_divPos, F.embedQ_mul, F.embedQ_mul,
        F.embedQ_divPos, F.embedQ_mul] at hq
    exact F.lt_of_lt_of_le hq
      (F.add_le_add hA_lb (F.mul_le_mul_of_nonneg_left hD0_lb hthird_nn))
  -- 16th-power upper bound on e2ga = exp(-2*g*a)
  have he2ga_le : F.le e2ga (F.embedQ T.e2ga_hi) := by
    apply F.pow16_le_of_chain he_nn (F.le_trans he_hi (F.embedQ_le_mono T.hea1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea16
  have he2ga_nn : F.le F.zero e2ga := F.sq_nonneg _
  -- Equality of embedded rational rho
  let rhoQ : Q :=
    Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a)) T.hBa_pos)
             T.g T.hg_num_pos
  have hrho_eq : F.embedQ rhoQ = rho := by
    unfold rhoQ rho b0
    rw [F.embedQ_divPos, F.embedQ_divPos, F.embedQ_one, F.embedQ_mul,
        F.embedQ_ofInt, F.embedQ_add, F.embedQ_ofNat]
    rfl
  -- rho < tanh(g*a)
  have hrho_lt : F.lt rho tanh_ga := by
    have hq := F.embedQ_lt_mono T.hrho_lt_tanh
    change F.lt (F.embedQ rhoQ)
                (F.embedQ (Q.divPos (Q.sub Q.one T.e2ga_hi) (Q.add Q.one T.e2ga_hi) T.he2ga_den_pos)) at hq
    rw [hrho_eq, F.embedQ_divPos, F.embedQ_sub, F.embedQ_add, F.embedQ_one] at hq
    exact F.lt_of_lt_of_le hq (F.cayley_ge_of_le he2ga_nn he2ga_le)
  -- H0 upper bound via rational H0Q
  let H0Q : Q :=
    Q.divPos (Q.mul (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq T.g)) T.e2ga_hi)
             (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq T.g))) T.hH0_den_pos
  have hH0_le_H0Q : F.le H0 (F.embedQ H0Q) := by
    unfold H0 H0Q
    rw [F.embedQ_divPos, F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt, F.embedQ_mul, F.embedQ_sq]
    have hC_hi_nn : F.le F.zero (F.embedQ (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq T.g))) :=
      F.le_trans (F.le_of_lt hC_pos) hC_hi
    have hnum_le : F.le (F.mul C e2ga)
                        (F.mul (F.embedQ (Q.sub (Q.mul (Q.mk' 1 2) (Q.sq pi_hi)) (Q.sq T.g)))
                               (F.embedQ T.e2ga_hi)) :=
      F.mul_le_mul hC_hi he2ga_le he2ga_nn hC_hi_nn
    have hnum_nn : F.le F.zero (F.mul C e2ga) := F.mul_nonneg (F.le_of_lt hC_pos) he2ga_nn
    have hden_lo_pos : F.lt F.zero
        (F.mul (F.embedNat 2) (F.mul (F.embedQ sqrt2_lo) (F.sq (F.embedQ T.g)))) := by
      have hq : F.lt F.zero (F.embedQ (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq T.g)))) := by
        rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.hH0_den_pos)
      rw [F.embedQ_mul, F.embedQ_ofInt, F.embedQ_mul, F.embedQ_sq] at hq
      exact hq
    have hg2_nn : F.le F.zero (F.sq (F.embedQ T.g)) := F.sq_nonneg _
    have hden_ge : F.le (F.mul (F.embedNat 2) (F.mul (F.embedQ sqrt2_lo) (F.sq (F.embedQ T.g))))
                        (F.mul (F.embedNat 2) (F.mul s2 (F.sq (F.embedQ T.g)))) :=
      F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_right hs2.1 hg2_nn) (F.embedNat_nonneg 2)
    have hstep1 := F.div_le_div_of_nonneg_left hnum_nn hden_lo_pos hden_ge
    have hstep2 := F.div_le_div_of_pos_right hnum_le hden_lo_pos
    exact F.le_trans hstep1 hstep2
  have hH0_lt : F.lt H0 (F.embedQ T.H0_target) :=
    F.lt_of_le_of_lt hH0_le_H0Q (F.embedQ_lt_mono T.hH0_lt)
  -- J < J_target < 1
  have hpow3 : ∀ q : Q, F.embedQ (Q.pow q 3) = F.pow (F.embedQ q) 3 := by
    intro q
    change F.embedQ (Q.mul q (Q.mul q (Q.mul q Q.one))) =
           F.mul (F.embedQ q) (F.mul (F.embedQ q) (F.mul (F.embedQ q) F.one))
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_mul, F.embedQ_one]
  have hfactor_nn : F.le F.zero (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3)) := by
    have h1 : F.le F.zero (F.add F.one rho) := by
      have hrho_nn : F.le F.zero rho := by
        rw [← hrho_eq, ← F.embedQ_zero]
        have hba : F.le F.zero (F.embedQ (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a)) T.hBa_pos)) := by
          rw [F.embedQ_divPos, F.embedQ_one]
          have hdp : F.lt F.zero (F.embedQ (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a))) := by
            rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.hBa_pos)
          exact F.mul_nonneg (F.le_of_lt F.zero_lt_one) (F.le_of_lt (F.inv_pos hdp))
        have hgp : F.lt F.zero (F.embedQ T.g) := by
          rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.g_pos
        rw [F.embedQ_zero]
        have hr : F.le F.zero (F.div (F.embedQ (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a)) T.hBa_pos))
                                     (F.embedQ T.g)) :=
          F.mul_nonneg hba (F.le_of_lt (F.inv_pos hgp))
        rw [← F.embedQ_divPos] at hr
        exact hr
      have h := F.add_le_add (F.le_of_lt F.zero_lt_one) hrho_nn
      rw [F.zero_add] at h; exact h
    have hden : F.lt F.zero (F.pow (F.sub F.one rho) 3) := by
      rw [← hrho_eq, ← F.embedQ_one, ← F.embedQ_sub, ← hpow3, ← F.embedQ_zero]
      exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.h1mrho3_pos)
    exact F.mul_nonneg h1 (F.le_of_lt (F.inv_pos hden))
  have hJ_lt : F.lt J (F.embedQ T.J_target) := by
    have h1 : F.le J (F.mul (F.embedQ H0Q) (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3))) :=
      F.mul_le_mul_of_nonneg_right hH0_le_H0Q hfactor_nn
    have h2 : F.lt (F.mul (F.embedQ H0Q) (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3)))
                   (F.embedQ T.J_target) := by
      have hq := F.embedQ_lt_mono T.hJ_lt
      change F.lt (F.embedQ (Q.mul H0Q (Q.divPos (Q.add Q.one rhoQ) (Q.pow (Q.sub Q.one rhoQ) 3) T.h1mrho3_pos)))
                  (F.embedQ T.J_target) at hq
      rw [F.embedQ_mul H0Q, F.embedQ_divPos (Q.add Q.one rhoQ), F.embedQ_add, F.embedQ_one,
          hpow3, F.embedQ_sub, F.embedQ_one, hrho_eq] at hq
      exact hq
    exact F.lt_of_le_of_lt h1 h2
  have hJt_lt : F.lt (F.embedQ T.J_target) F.one := by
    rw [← F.embedQ_one]; exact F.embedQ_lt_mono T.hJ_target_lt_one
  exact ⟨hC_pos, hk_lt_pi, hka_lt, ⟨hAD_pos, hAD_gt⟩, hrho_lt, hH0_lt, ⟨hJ_lt, hJt_lt⟩⟩

/--
**Cross 1-Trace Scalar Lift (`Row 2`) in Any Ordered Field:**
Given `T : OneTraceCrossCert` and ordered-field quantities satisfying the supplied defining
equations and Taylor/trig hypotheses, returns `0 < L`, `k < pi/2`, `k*a < pi/2`,
`0 < AD_target < A + D0/3`, `rho < tanh(g*a)`, `H0 < H0_target`, `J < J_target < 1`,
and the coordinate-odd margin `0 < odd_target < 1 - (L + W_0)/(pi/2)^2 - 1/(2*B)`.
(Purely rational bounds `W0 < 1/20` and near-prism margins are proved in `T.hW0_lt_m` and `T.hnear_prism`.)
-/
theorem certify_one_trace_cross {R : Type} (F : OrderedField R) (T : OneTraceCrossCert)
    {pi s2 k e16 A D0 : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hs2_nn : F.le F.zero s2) (hs2_sq : F.sq s2 = F.embedNat 2)
    (hk_nn : F.le F.zero k)
    (hk_sq : F.sq k = F.add (F.sub (F.sq (F.mul (F.embedQ (Q.mk' 1 2)) pi))
                                   (F.sq (F.embedQ T.g)))
                            (F.embedQ (Q.mk' 1 20)))
    -- Monotonicity + Taylor bounds for A = k*cot(ka) and D0 = -k*tan(k)
    (hA_lb : F.le (F.div (F.mul (F.embedQ T.k_lo) (F.embedQ T.cos_ka_hi_l))
                         (F.embedQ T.sin_ka_hi_u)) A)
    (hD0_lb : F.le (F.neg (F.div (F.mul (F.embedQ T.k_hi) (F.embedQ T.sin_k_hi_u))
                                 (F.embedQ T.cos_k_hi_l))) D0)
    -- 16th-power Taylor upper bound on e16 = exp(-g*a/8)
    (he_nn : F.le F.zero e16)
    (he_hi : F.le e16 (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul T.g T.a))))) :
    let p := F.mul (F.embedQ (Q.mk' 1 2)) pi
    let L := F.sub (F.sq p) (F.sq (F.embedQ T.g))
    let W0 := F.embedQ (Q.mk' 1 (4 * T.B * T.B) (Nat.mul_pos (Nat.mul_pos (by decide) T.B_pos) T.B_pos))
    let b0 := F.div F.one (F.mul (F.embedNat 2) (F.add (F.embedNat T.B) (F.embedQ T.a)))
    let rho := F.div b0 (F.embedQ T.g)
    let e2ga := F.sq (F.sq (F.sq (F.sq e16)))
    let tanh_ga := F.div (F.sub F.one e2ga) (F.add F.one e2ga)
    let H0 := F.div (F.mul L e2ga) (F.mul (F.embedNat 2) (F.mul s2 (F.sq (F.embedQ T.g))))
    let J := F.mul H0 (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3))
    let odd_margin := F.sub (F.sub F.one (F.div (F.add L W0) (F.sq p)))
                            (F.embedQ (Q.mk' 1 (2 * T.B) (Nat.mul_pos (by decide) T.B_pos)))
    F.lt F.zero L ∧
    F.lt k p ∧
    F.lt (F.mul k (F.embedQ T.a)) p ∧
    (F.lt F.zero (F.embedQ T.AD_target) ∧
     F.lt (F.embedQ T.AD_target) (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0))) ∧
    F.lt rho tanh_ga ∧
    F.lt H0 (F.embedQ T.H0_target) ∧
    (F.lt J (F.embedQ T.J_target) ∧ F.lt (F.embedQ T.J_target) F.one) ∧
    (F.lt F.zero (F.embedQ T.odd_target) ∧ F.lt (F.embedQ T.odd_target) odd_margin) := by
  intro p L W0 b0 rho e2ga tanh_ga H0 J odd_margin
  have hs2 := sqrt2_enclosure F hs2_nn hs2_sq
  have hhalf_nn : F.le F.zero (F.embedQ (Q.mk' 1 2)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hthird_nn : F.le F.zero (F.embedQ (Q.mk' 1 3)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hp_lo : F.le (F.embedQ (Q.mul (Q.mk' 1 2) pi_lo)) p := by
    rw [F.embedQ_mul]; exact F.mul_le_mul_of_nonneg_left hpi_lo hhalf_nn
  have hp_hi : F.le p (F.embedQ (Q.mul (Q.mk' 1 2) pi_hi)) := by
    rw [F.embedQ_mul]; exact F.mul_le_mul_of_nonneg_left hpi_hi hhalf_nn
  have hp_lo_nn : F.le F.zero (F.embedQ (Q.mul (Q.mk' 1 2) pi_lo)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hp_nn : F.le F.zero p := F.le_trans hp_lo_nn hp_lo
  have hp2_lo : F.le (F.embedQ (Q.sq (Q.mul (Q.mk' 1 2) pi_lo))) (F.sq p) := by
    rw [F.embedQ_sq]; exact F.sq_le_sq_of_nonneg hp_lo_nn hp_lo
  have hp2_hi : F.le (F.sq p) (F.embedQ (Q.sq (Q.mul (Q.mk' 1 2) pi_hi))) := by
    rw [F.embedQ_sq]; exact F.sq_le_sq_of_nonneg hp_nn hp_hi
  -- Bounds on L = C
  have hL_lo : F.le (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)) (Q.sq T.g))) L := by
    rw [F.embedQ_sub, F.embedQ_sq T.g]
    exact F.sub_le_sub hp2_lo (F.le_refl _)
  have hL_hi : F.le L (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq T.g))) := by
    rw [F.embedQ_sub, F.embedQ_sq T.g]
    exact F.sub_le_sub hp2_hi (F.le_refl _)
  have hL_pos : F.lt F.zero L := by
    have h0 : F.lt F.zero (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)) (Q.sq T.g))) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.hC_pos
    exact F.lt_of_lt_of_le h0 hL_lo
  -- Enclosure k <= k_hi
  have hk_hi : F.le k (F.embedQ T.k_hi) := by
    have hkhi_nn : F.le F.zero (F.embedQ T.k_hi) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt T.k_hi_pos)
    apply F.le_of_sq_le_sq_of_nonneg hk_nn hkhi_nn
    rw [hk_sq, ← F.embedQ_sq T.k_hi]
    have h1 := F.embedQ_le_mono T.hk_hi_sq
    rw [F.embedQ_add] at h1
    exact F.le_trans (F.add_le_add_right hL_hi _) h1
  have hk_lt_p : F.lt k p :=
    F.lt_of_le_of_lt hk_hi (F.lt_of_lt_of_le (F.embedQ_lt_mono T.hk_lt_half_pi) hp_lo)
  have ha_nn : F.le F.zero (F.embedQ T.a) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt T.a_pos)
  have hka_lt_p : F.lt (F.mul k (F.embedQ T.a)) p := by
    have h1 : F.le (F.mul k (F.embedQ T.a)) (F.embedQ (Q.mul T.k_hi T.a)) := by
      rw [F.embedQ_mul]; exact F.mul_le_mul_of_nonneg_right hk_hi ha_nn
    exact F.lt_of_le_of_lt h1 (F.lt_of_lt_of_le (F.embedQ_lt_mono T.hka_lt_half_pi) hp_lo)
  -- A + D0/3 > AD_target > 0
  have hAD_pos : F.lt F.zero (F.embedQ T.AD_target) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.hAD_target_pos
  have hAD_gt : F.lt (F.embedQ T.AD_target) (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0)) := by
    have hq := F.embedQ_lt_mono T.hAD_margin
    rw [F.embedQ_sub, F.embedQ_divPos, F.embedQ_mul, F.embedQ_mul,
        F.embedQ_divPos, F.embedQ_mul, F.sub_eq_add_neg, ← F.mul_neg] at hq
    exact F.lt_of_lt_of_le hq
      (F.add_le_add hA_lb (F.mul_le_mul_of_nonneg_left hD0_lb hthird_nn))
  -- 16th-power upper bound on e2ga
  have he2ga_le : F.le e2ga (F.embedQ T.e2ga_hi) := by
    apply F.pow16_le_of_chain he_nn (F.le_trans he_hi (F.embedQ_le_mono T.hea1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono T.hea16
  have he2ga_nn : F.le F.zero e2ga := F.sq_nonneg _
  let rhoQ : Q :=
    Q.divPos (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a)) T.hBa_pos)
             T.g T.hg_num_pos
  have hrho_eq : F.embedQ rhoQ = rho := by
    unfold rhoQ rho b0
    rw [F.embedQ_divPos, F.embedQ_divPos, F.embedQ_one, F.embedQ_mul,
        F.embedQ_ofInt, F.embedQ_add, F.embedQ_ofNat]
    rfl
  have hrho_lt : F.lt rho tanh_ga := by
    have hq := F.embedQ_lt_mono T.hrho_lt_tanh
    change F.lt (F.embedQ rhoQ)
                (F.embedQ (Q.divPos (Q.sub Q.one T.e2ga_hi) (Q.add Q.one T.e2ga_hi) T.he2ga_den_pos)) at hq
    rw [hrho_eq, F.embedQ_divPos, F.embedQ_sub, F.embedQ_add, F.embedQ_one] at hq
    exact F.lt_of_lt_of_le hq (F.cayley_ge_of_le he2ga_nn he2ga_le)
  -- H0 and J
  let H0Q : Q :=
    Q.divPos (Q.mul (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq T.g)) T.e2ga_hi)
             (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq T.g))) T.hH0_den_pos
  have hH0_le_H0Q : F.le H0 (F.embedQ H0Q) := by
    unfold H0 H0Q
    rw [F.embedQ_divPos, F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt, F.embedQ_mul, F.embedQ_sq]
    have hL_hi_nn : F.le F.zero (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq T.g))) :=
      F.le_trans (F.le_of_lt hL_pos) hL_hi
    have hnum_le : F.le (F.mul L e2ga)
                        (F.mul (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq T.g)))
                               (F.embedQ T.e2ga_hi)) :=
      F.mul_le_mul hL_hi he2ga_le he2ga_nn hL_hi_nn
    have hnum_nn : F.le F.zero (F.mul L e2ga) := F.mul_nonneg (F.le_of_lt hL_pos) he2ga_nn
    have hden_lo_pos : F.lt F.zero
        (F.mul (F.embedNat 2) (F.mul (F.embedQ sqrt2_lo) (F.sq (F.embedQ T.g)))) := by
      have hq : F.lt F.zero (F.embedQ (Q.mul (Q.ofInt 2) (Q.mul sqrt2_lo (Q.sq T.g)))) := by
        rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.hH0_den_pos)
      rw [F.embedQ_mul, F.embedQ_ofInt, F.embedQ_mul, F.embedQ_sq] at hq
      exact hq
    have hg2_nn : F.le F.zero (F.sq (F.embedQ T.g)) := F.sq_nonneg _
    have hden_ge : F.le (F.mul (F.embedNat 2) (F.mul (F.embedQ sqrt2_lo) (F.sq (F.embedQ T.g))))
                        (F.mul (F.embedNat 2) (F.mul s2 (F.sq (F.embedQ T.g)))) :=
      F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_right hs2.1 hg2_nn) (F.embedNat_nonneg 2)
    exact F.le_trans (F.div_le_div_of_nonneg_left hnum_nn hden_lo_pos hden_ge)
                     (F.div_le_div_of_pos_right hnum_le hden_lo_pos)
  have hH0_lt : F.lt H0 (F.embedQ T.H0_target) :=
    F.lt_of_le_of_lt hH0_le_H0Q (F.embedQ_lt_mono T.hH0_lt)
  have hpow3 : ∀ q : Q, F.embedQ (Q.pow q 3) = F.pow (F.embedQ q) 3 := by
    intro q
    change F.embedQ (Q.mul q (Q.mul q (Q.mul q Q.one))) =
           F.mul (F.embedQ q) (F.mul (F.embedQ q) (F.mul (F.embedQ q) F.one))
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_mul, F.embedQ_one]
  have hfactor_nn : F.le F.zero (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3)) := by
    have h1 : F.le F.zero (F.add F.one rho) := by
      have hrho_nn : F.le F.zero rho := by
        rw [← hrho_eq]
        have hba : F.le F.zero (F.embedQ (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a)) T.hBa_pos)) := by
          rw [F.embedQ_divPos, F.embedQ_one]
          have hdp : F.lt F.zero (F.embedQ (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a))) := by
            rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.hBa_pos)
          exact F.mul_nonneg (F.le_of_lt F.zero_lt_one) (F.le_of_lt (F.inv_pos hdp))
        have hgp : F.lt F.zero (F.embedQ T.g) := by
          rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.g_pos
        have hr : F.le F.zero (F.div (F.embedQ (Q.divPos Q.one (Q.mul (Q.ofInt 2) (Q.add (Q.ofNat T.B) T.a)) T.hBa_pos))
                                     (F.embedQ T.g)) :=
          F.mul_nonneg hba (F.le_of_lt (F.inv_pos hgp))
        rw [← F.embedQ_divPos] at hr
        exact hr
      have h := F.add_le_add (F.le_of_lt F.zero_lt_one) hrho_nn
      rw [F.zero_add] at h; exact h
    have hden : F.lt F.zero (F.pow (F.sub F.one rho) 3) := by
      rw [← hrho_eq, ← F.embedQ_one, ← F.embedQ_sub, ← hpow3, ← F.embedQ_zero]
      exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.h1mrho3_pos)
    exact F.mul_nonneg h1 (F.le_of_lt (F.inv_pos hden))
  have hJ_lt : F.lt J (F.embedQ T.J_target) := by
    have h1 : F.le J (F.mul (F.embedQ H0Q) (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3))) :=
      F.mul_le_mul_of_nonneg_right hH0_le_H0Q hfactor_nn
    have h2 : F.lt (F.mul (F.embedQ H0Q) (F.div (F.add F.one rho) (F.pow (F.sub F.one rho) 3)))
                   (F.embedQ T.J_target) := by
      have hq := F.embedQ_lt_mono T.hJ_lt
      change F.lt (F.embedQ (Q.mul H0Q (Q.divPos (Q.add Q.one rhoQ) (Q.pow (Q.sub Q.one rhoQ) 3) T.h1mrho3_pos)))
                  (F.embedQ T.J_target) at hq
      rw [F.embedQ_mul H0Q, F.embedQ_divPos (Q.add Q.one rhoQ), F.embedQ_add, F.embedQ_one,
          hpow3, F.embedQ_sub, F.embedQ_one, hrho_eq] at hq
      exact hq
    exact F.lt_of_le_of_lt h1 h2
  have hJt_lt : F.lt (F.embedQ T.J_target) F.one := by
    rw [← F.embedQ_one]; exact F.embedQ_lt_mono T.hJ_target_lt_one
  -- Coordinate-odd margin > odd_target > 0
  have hodd_pos : F.lt F.zero (F.embedQ T.odd_target) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono T.hodd_target_pos
  have hodd_gt : F.lt (F.embedQ T.odd_target) odd_margin := by
    have hq := F.embedQ_lt_mono T.hodd_margin
    rw [F.embedQ_sub, F.embedQ_sub, F.embedQ_one, F.embedQ_divPos, F.embedQ_add] at hq
    have hW0_nn : F.le F.zero W0 := by
      unfold W0
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by
        unfold Q.le Q.zero Q.ofInt Q.mk'
        simp only
        rw [Int.zero_mul]
        exact by decide)
    have hnum_nn : F.le F.zero (F.add L W0) := by
      have h := F.add_le_add (F.le_of_lt hL_pos) hW0_nn
      rw [F.zero_add] at h; exact h
    have hp2_lo_pos : F.lt F.zero (F.embedQ (Q.sq (Q.mul (Q.mk' 1 2) pi_lo))) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr T.hp2_lo_pos)
    have hdiv_le : F.le (F.div (F.add L W0) (F.sq p))
                        (F.div (F.add (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq T.g))) W0)
                               (F.embedQ (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)))) :=
      F.le_trans (F.div_le_div_of_nonneg_left hnum_nn hp2_lo_pos hp2_lo)
                 (F.div_le_div_of_pos_right (F.add_le_add_right hL_hi W0) hp2_lo_pos)
    have hmargin_ge : F.le
        (F.sub (F.sub F.one
          (F.div (F.add (F.embedQ (Q.sub (Q.sq (Q.mul (Q.mk' 1 2) pi_hi)) (Q.sq T.g))) W0)
                 (F.embedQ (Q.sq (Q.mul (Q.mk' 1 2) pi_lo)))))
          (F.embedQ (Q.mk' 1 (2 * T.B) (Nat.mul_pos (by decide) T.B_pos))))
        odd_margin :=
      F.sub_le_sub (F.sub_le_sub (F.le_refl F.one) hdiv_le) (F.le_refl _)
    exact F.lt_of_lt_of_le hq hmargin_ge
  exact ⟨hL_pos, hk_lt_p, hka_lt_p, ⟨hAD_pos, hAD_gt⟩, hrho_lt, hH0_lt,
         ⟨hJ_lt, hJt_lt⟩, ⟨hodd_pos, hodd_gt⟩⟩

/-!
## 7. Abstract 1-Trace Form-Splitting Nonnegativity & Negative-2-Plane Obstruction
-/

section OneTraceComposition

variable {R V : Type} (F : OrderedField R)

/--
**Abstract 1-Trace Kernel Nonnegativity Lemma:**
On `ker(F_0)`, if the shifted quadratic form `Q_form` decomposes into cube (`>= (D_0/3) * f0^2`),
near-cone (`>= A * f0^2`), and far-cone Volterra (`>= (1 - J) * v^2`) pieces with
`A + D_0/3 > 0` and `J < 1`, then `Q_form u >= 0` for all `u in ker(F_0)`.
-/
theorem one_trace_kernel_nonneg
    (F0 Q_form q_cube q_near q_far f0_sq v_sq : V → R)
    (A D0 J : R)
    (hAD_pos : F.lt F.zero (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0)))
    (hJ_lt : F.lt J F.one)
    (hsplit : ∀ u, F0 u = F.zero →
      F.le (F.add (F.add (q_cube u) (q_near u)) (q_far u)) (Q_form u))
    (hcube : ∀ u, F0 u = F.zero →
      F.le (F.mul (F.mul (F.embedQ (Q.mk' 1 3)) D0) (f0_sq u)) (q_cube u))
    (hnear : ∀ u, F0 u = F.zero →
      F.le (F.mul A (f0_sq u)) (q_near u))
    (hfar : ∀ u, F0 u = F.zero →
      F.le (F.mul (F.sub F.one J) (v_sq u)) (q_far u))
    (hf0_nn : ∀ u, F.le F.zero (f0_sq u))
    (hv_nn : ∀ u, F.le F.zero (v_sq u)) :
    ∀ u, F0 u = F.zero → F.le F.zero (Q_form u) := by
  intro u hu
  have h1 : F.le (F.mul (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0)) (f0_sq u))
                 (F.add (q_cube u) (q_near u)) := by
    rw [F.right_distrib, F.add_comm]
    exact F.add_le_add (hcube u hu) (hnear u hu)
  have h1_nn : F.le F.zero (F.add (q_cube u) (q_near u)) :=
    F.le_trans (F.mul_nonneg (F.le_of_lt hAD_pos) (hf0_nn u)) h1
  have h2_nn : F.le F.zero (q_far u) :=
    F.le_trans (F.mul_nonneg (F.le_of_lt (F.sub_pos_of_lt hJ_lt)) (hv_nn u)) (hfar u hu)
  have hsum : F.le F.zero (F.add (F.add (q_cube u) (q_near u)) (q_far u)) := by
    have h := F.add_le_add h1_nn h2_nn
    rw [F.zero_add] at h; exact h
  exact F.le_trans hsum (hsplit u hu)

/--
**Analytic 1-Trace No-Negative-2-Plane Obstruction:**
Direct composition of `one_trace_kernel_nonneg` with `no_negative_two_plane_of_linear_kernel_nonneg`
from `TraceKernel.lean`: no strictly negative 2-plane exists whenever the cube, near-cone, and
far-cone Volterra bounds hold with `A + D_0/3 > 0` and `J < 1`.
-/
theorem one_trace_no_negative_two_plane
    (add : V → V → V) (smul : R → V → V)
    (F0 Q_form q_cube q_near q_far f0_sq v_sq : V → R)
    (A D0 J : R) (u v : V)
    (hF0_lin : ∀ a b : R, F0 (add (smul a u) (smul b v)) =
      F.add (F.mul a (F0 u)) (F.mul b (F0 v)))
    (hAD_pos : F.lt F.zero (F.add A (F.mul (F.embedQ (Q.mk' 1 3)) D0)))
    (hJ_lt : F.lt J F.one)
    (hsplit : ∀ w, F0 w = F.zero →
      F.le (F.add (F.add (q_cube w) (q_near w)) (q_far w)) (Q_form w))
    (hcube : ∀ w, F0 w = F.zero →
      F.le (F.mul (F.mul (F.embedQ (Q.mk' 1 3)) D0) (f0_sq w)) (q_cube w))
    (hnear : ∀ w, F0 w = F.zero →
      F.le (F.mul A (f0_sq w)) (q_near w))
    (hfar : ∀ w, F0 w = F.zero →
      F.le (F.mul (F.sub F.one J) (v_sq w)) (q_far w))
    (hf0_nn : ∀ w, F.le F.zero (f0_sq w))
    (hv_nn : ∀ w, F.le F.zero (v_sq w)) :
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_form (add (smul a u) (smul b v))) F.zero) :=
  no_negative_two_plane_of_linear_kernel_nonneg F add smul F0 Q_form u v hF0_lin
    (one_trace_kernel_nonneg F F0 Q_form q_cube q_near q_far f0_sq v_sq A D0 J
      hAD_pos hJ_lt hsplit hcube hnear hfar hf0_nn hv_nn)

end OneTraceComposition

end Fichera
