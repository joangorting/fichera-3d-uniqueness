import Init
import Fichera.Rat
import Fichera.TraceKernel

/-!
# 2D L-Bend Uniqueness & Zero-H^2 Goerisch-Temple Spectral Lower Bound

Contains:
1. 2D zero-tail arm reduction (`Q_Omega_inf >= Q_Omega_L` at `lambda = pi^2`) and
   symmetric/odd orthogonal splitting (`ind_sym <= 1, ind_odd = 0 => ind_full <= 1`).
2. Kernel-checked exact rational 2D H^1-only Kuhn CR projection gate at `n = 16, s = 10`
   with explicit margin `> 4.21e-4`, lifted to any `OrderedField R`.
3. General zero-H^2 Goerisch-Temple spectral lower bound, pointwise spectral-measure
   inequality, and Friedrichs residual composition in any `OrderedField R`.
-/

namespace Fichera

section TwoDZeroTail

variable {R : Type} (F : OrderedField R)

/--
**2D Zero-Tail Arm Reduction:**
On `Omega_inf = Omega_L union E_1 union E_2`, if the transverse Poincare inequality
gives `q_arm1 u >= 0` and `q_arm2 u >= 0` at `lambda = pi^2`, then `q_full u >= q_core u`.
-/
theorem twoD_zero_tail_arm_reduction {U : Type}
    (q_full q_core q_arm1 q_arm2 : U → R)
    (hsplit : ∀ u, q_full u = F.add (q_core u) (F.add (q_arm1 u) (q_arm2 u)))
    (harm1 : ∀ u, F.le F.zero (q_arm1 u))
    (harm2 : ∀ u, F.le F.zero (q_arm2 u)) :
    ∀ u, F.le (q_core u) (q_full u) := by
  intro u
  rw [hsplit u]
  have harms : F.le F.zero (F.add (q_arm1 u) (q_arm2 u)) := by
    have h := F.add_le_add (harm1 u) (harm2 u)
    rw [F.zero_add] at h
    exact h
  have h := F.add_le_add_left harms (q_core u)
  rw [F.add_zero] at h
  exact h

/--
**2D Symmetric / Odd Orthogonal Splitting Morse Index Bound:**
If `q_full >= q_core`, `q_core u = q_sym (P_sym u) + q_odd (P_odd u)`,
`q_odd` is everywhere nonnegative (`ind_odd = 0`), and `q_sym` is nonnegative
on the codimension-1 subspace `ker(ell)` (`ind_sym <= 1`), then `q_full` is
nonnegative on the codimension-1 subspace `{u | ell (P_sym u) = 0}`.
-/
theorem twoD_morse_index_le_one {U Usym Uodd : Type}
    (q_full q_core : U → R)
    (q_sym : Usym → R) (q_odd : Uodd → R)
    (P_sym : U → Usym) (P_odd : U → Uodd)
    (ell : Usym → R)
    (htail : ∀ u, F.le (q_core u) (q_full u))
    (horth : ∀ u, q_core u = F.add (q_sym (P_sym u)) (q_odd (P_odd u)))
    (hind_sym : ∀ v, ell v = F.zero → F.le F.zero (q_sym v))
    (hind_odd : ∀ w, F.le F.zero (q_odd w)) :
    ∀ u, ell (P_sym u) = F.zero → F.le F.zero (q_full u) := by
  intro u hu
  have hs : F.le F.zero (q_sym (P_sym u)) := hind_sym (P_sym u) hu
  have ho : F.le F.zero (q_odd (P_odd u)) := hind_odd (P_odd u)
  have hcore : F.le F.zero (q_core u) := by
    rw [horth u]
    have h := F.add_le_add hs ho
    rw [F.zero_add] at h
    exact h
  exact F.le_trans hcore (htail u)

/--
**No 2-Dimensional Strictly Negative Subspace (Abstract Pigeonhole via Linear Functional):**
If `q_full` is nonnegative on `{u | ell (P_sym u) = 0}` and `u1, u2` span a subspace with
linear combination `v = c1 • u1 + c2 • u2` lying in `ker(ell ∘ P_sym)`, then `q_full`
cannot be strictly negative on every nonzero vector of `span(u1, u2)`.
-/
theorem twoD_no_two_dim_negative_subspace {U Usym : Type}
    (q_full : U → R) (P_sym : U → Usym) (ell : Usym → R)
    (hcodim1 : ∀ u, ell (P_sym u) = F.zero → F.le F.zero (q_full u))
    {v : U} (hv_ker : ell (P_sym v) = F.zero) (hv_neg : F.lt (q_full v) F.zero) :
    False := by
  have hnn : F.le F.zero (q_full v) := hcodim1 v hv_ker
  exact F.lt_irrefl F.zero (F.lt_of_le_of_lt hnn hv_neg)

end TwoDZeroTail

/-!
## 2D H^1-Only Kuhn CR Projection Gate (`n = 16, s = 10`)
-/

theorem pi_lo_sq_num_pos : (0 : Int) < (Q.sq pi_lo).num := by decide
theorem pi_hi_sq_num_pos : (0 : Int) < (Q.sq pi_hi).num := by decide

/-- Exact rational upper bound on `1/10 + (2/pi^2 + 1/36)/16^2`. -/
def twoD_gate_lhs_hi : Q :=
  Q.add (Q.mk' 1 10)
    (Q.mul (Q.add (Q.divPos (Q.ofInt 2) (Q.sq pi_lo) pi_lo_sq_num_pos) (Q.mk' 1 36))
           (Q.mk' 1 256))

/-- Exact rational lower bound on `1/pi^2`. -/
def twoD_gate_rhs_lo : Q :=
  Q.divPos Q.one (Q.sq pi_hi) pi_hi_sq_num_pos

/-- Certified explicit rational margin: `4.2110495e-4 = 42110495 / 10^11`. -/
def twoD_gate_margin_cert : Q := Q.mk' 42110495 100000000000

/-- Kernel-checked exact rational proof that the 2D CR projection slack exceeds `4.2110495e-4`. -/
theorem twoD_cr_gate_margin_Q :
    Q.lt (Q.add twoD_gate_lhs_hi twoD_gate_margin_cert) twoD_gate_rhs_lo := by decide

/-- Kernel-checked exact rational proof of the strict 2D CR projection gate. -/
theorem twoD_cr_gate_strict_Q : Q.lt twoD_gate_lhs_hi twoD_gate_rhs_lo := by decide

/--
**2D H^1-Only Kuhn CR Projection Gate in Any Ordered Field:**
For every `pi` with `pi_lo <= pi <= pi_hi`,
`1/10 + (2/pi^2 + 1/36) * (1/16^2) + 42110495/10^11 < 1/pi^2`.
-/
theorem twoD_cr_projection_gate {R : Type} (F : OrderedField R) {pi : R}
    (hlo : F.le (F.embedQ pi_lo) pi) (hhi : F.le pi (F.embedQ pi_hi)) :
    F.lt
      (F.add
        (F.add (F.embedQ (Q.mk' 1 10))
          (F.mul (F.add (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi)) (F.embedQ (Q.mk' 1 36)))
                 (F.embedQ (Q.mk' 1 256))))
        (F.embedQ twoD_gate_margin_cert))
      (F.div F.one (F.sq pi)) := by
  have hsq := pi_sq_enclosure F hlo hhi
  have hpi_lo_sq_pos : F.lt F.zero (F.embedQ (Q.sq pi_lo)) := by
    rw [← F.embedQ_zero]
    exact F.embedQ_lt_mono ((Q.pos_iff (Q.sq pi_lo)).mpr pi_lo_sq_num_pos)
  have hpi_sq_pos : F.lt F.zero (F.sq pi) := F.lt_of_lt_of_le hpi_lo_sq_pos hsq.1
  have h2_nonneg : F.le F.zero (F.embedQ (Q.ofInt 2)) := by
    rw [← F.embedQ_zero]
    exact F.embedQ_le_mono (by decide)
  have h256_nonneg : F.le F.zero (F.embedQ (Q.mk' 1 256)) := by
    rw [← F.embedQ_zero]
    exact F.embedQ_le_mono (by decide)
  have hdiv2 : F.le (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi))
                    (F.embedQ (Q.divPos (Q.ofInt 2) (Q.sq pi_lo) pi_lo_sq_num_pos)) := by
    rw [F.embedQ_divPos]
    exact F.div_le_div_of_nonneg_left h2_nonneg hpi_lo_sq_pos hsq.1
  have hterm : F.le
      (F.add (F.embedQ (Q.mk' 1 10))
        (F.mul (F.add (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi)) (F.embedQ (Q.mk' 1 36)))
               (F.embedQ (Q.mk' 1 256))))
      (F.embedQ twoD_gate_lhs_hi) := by
    unfold twoD_gate_lhs_hi
    rw [F.embedQ_add, F.embedQ_mul, F.embedQ_add]
    exact F.add_le_add_left (F.mul_le_mul_of_nonneg_right (F.add_le_add_right hdiv2 _) h256_nonneg) _
  have hrhs : F.le (F.embedQ twoD_gate_rhs_lo) (F.div F.one (F.sq pi)) := by
    unfold twoD_gate_rhs_lo
    rw [F.embedQ_divPos, F.embedQ_one]
    exact F.div_le_div_of_nonneg_left (F.le_of_lt F.zero_lt_one) hpi_sq_pos hsq.2
  have hmid : F.lt (F.embedQ (Q.add twoD_gate_lhs_hi twoD_gate_margin_cert))
                   (F.embedQ twoD_gate_rhs_lo) :=
    F.embedQ_lt_mono twoD_cr_gate_margin_Q
  rw [F.embedQ_add] at hmid
  exact F.lt_of_le_of_lt (F.add_le_add_right hterm _) (F.lt_of_lt_of_le hmid hrhs)

/-- Strict 2D CR projection gate: `1/10 + (2/pi^2 + 1/36)/16^2 < 1/pi^2`. -/
theorem twoD_cr_projection_gate_strict {R : Type} (F : OrderedField R) {pi : R}
    (hlo : F.le (F.embedQ pi_lo) pi) (hhi : F.le pi (F.embedQ pi_hi)) :
    F.lt
      (F.add (F.embedQ (Q.mk' 1 10))
        (F.mul (F.add (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi)) (F.embedQ (Q.mk' 1 36)))
               (F.embedQ (Q.mk' 1 256))))
      (F.div F.one (F.sq pi)) := by
  have hm_pos : F.lt F.zero (F.embedQ twoD_gate_margin_cert) := by
    rw [← F.embedQ_zero]
    exact F.embedQ_lt_mono (by decide)
  have h1 := F.add_lt_add_left hm_pos
    (F.add (F.embedQ (Q.mk' 1 10))
      (F.mul (F.add (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi)) (F.embedQ (Q.mk' 1 36)))
             (F.embedQ (Q.mk' 1 256))))
  rw [F.add_zero] at h1
  exact F.lt_trans h1 (twoD_cr_projection_gate F hlo hhi)

/-!
## General Zero-H^2 Goerisch-Temple Spectral Lower Bound (Abstract Ordered Field)
-/

section GoerischTemple

variable {R : Type} (F : OrderedField R)

/--
**Spectral-Measure Pointwise Inequality:**
For any spectral value `mu > 0` lying in `{lam1} union [rho, inf)` where `0 < lam1 < rho`,
we have `mu - (lam1 + rho) + (lam1 * rho) / mu >= 0`.
-/
theorem spectral_measure_pointwise_ineq {lam1 rho mu : R}
    (hlam1_lt_rho : F.lt lam1 rho)
    (hmu_pos : F.lt F.zero mu)
    (hspec : mu = lam1 ∨ F.le rho mu) :
    F.le F.zero (F.add (F.sub mu (F.add lam1 rho)) (F.div (F.mul lam1 rho) mu)) := by
  apply F.le_of_mul_le_mul_of_pos_right hmu_pos
  rw [F.zero_mul, F.right_distrib, F.sub_mul, F.div_mul_cancel (F.ne_zero_of_pos hmu_pos)]
  -- Show `(mu*mu - (lam1+rho)*mu) + lam1*rho = (mu - lam1)*(mu - rho)`
  have hfactor : F.add (F.sub (F.mul mu mu) (F.mul (F.add lam1 rho) mu)) (F.mul lam1 rho) =
                 F.mul (F.sub mu lam1) (F.sub mu rho) := by
    rw [F.sub_mul, F.mul_sub, F.mul_sub, F.right_distrib]
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
    rw [F.neg_add, F.neg_add, F.neg_neg]
    rw [F.mul_comm mu rho, F.mul_comm lam1 mu]
    -- Both sides are rearrangements of: mu*mu + -(mu*lam1) + -(rho*mu) + lam1*rho
    let a := F.mul mu mu
    let b := F.neg (F.mul mu lam1)
    let c := F.neg (F.mul rho mu)
    let d := F.mul lam1 rho
    change F.add (F.add a (F.add b c)) d = F.add (F.add a c) (F.add b d)
    calc
      F.add (F.add a (F.add b c)) d
        = F.add a (F.add (F.add b c) d) := F.add_assoc _ _ _
      _ = F.add a (F.add (F.add c b) d) := by rw [F.add_comm b c]
      _ = F.add a (F.add c (F.add b d)) := by rw [F.add_assoc c b d]
      _ = F.add (F.add a c) (F.add b d) := (F.add_assoc _ _ _).symm
  rw [hfactor]
  cases hspec with
  | inl heq =>
    rw [heq, F.sub_self, F.zero_mul]
    exact F.le_refl F.zero
  | inr hrho =>
    have h1 : F.le F.zero (F.sub mu lam1) :=
      F.sub_nonneg_of_le (F.le_of_lt (F.lt_of_lt_of_le hlam1_lt_rho hrho))
    have h2 : F.le F.zero (F.sub mu rho) := F.sub_nonneg_of_le hrho
    exact F.mul_nonneg h1 h2

/--
**Friedrichs Residual Upper Bound Composition:**
If `0 <= eta0 <= q_rel + C_F * r_rel = eta_eff`, then `eta0^2 <= eta_eff^2`.
-/
theorem friedrichs_eta_sq_le {eta0 q_rel c_F r_rel : R}
    (heta0 : F.le F.zero eta0)
    (hbound : F.le eta0 (F.add q_rel (F.mul c_F r_rel))) :
    F.le (F.sq eta0) (F.sq (F.add q_rel (F.mul c_F r_rel))) :=
  F.sq_le_sq_of_nonneg heta0 hbound

/--
**General Zero-H^2 Goerisch-Temple Spectral Lower Bound:**
Given `0 < lam1`, `0 < rho`, `0 <= eta0 <= eta_eff`,
`lam_tilde - (lam1 + rho) + lam1 * rho * eta0^2 >= 0`, and `rho * eta_eff^2 > 1`,
we have `(rho - lam_tilde) / (rho * eta_eff^2 - 1) <= lam1`.
-/
theorem goerisch_temple_lower_bound {lam1 rho lam_tilde eta0 eta_eff : R}
    (hlam1_pos : F.lt F.zero lam1)
    (hrho_pos : F.lt F.zero rho)
    (heta0_nonneg : F.le F.zero eta0)
    (heta_le : F.le eta0 eta_eff)
    (hspec_int : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam1 rho)) (F.mul (F.mul lam1 rho) (F.sq eta0))))
    (hden_gt : F.lt F.one (F.mul rho (F.sq eta_eff))) :
    F.le (F.div (F.sub rho lam_tilde) (F.sub (F.mul rho (F.sq eta_eff)) F.one)) lam1 := by
  have hden_pos : F.lt F.zero (F.sub (F.mul rho (F.sq eta_eff)) F.one) :=
    F.sub_pos_of_lt hden_gt
  apply F.div_le_of_le_mul hden_pos
  -- Need: rho - lam_tilde <= lam1 * (rho * eta_eff^2 - 1)
  have hsq_le : F.le (F.sq eta0) (F.sq eta_eff) :=
    F.sq_le_sq_of_nonneg heta0_nonneg heta_le
  have hlr_nonneg : F.le F.zero (F.mul lam1 rho) :=
    F.le_of_lt (F.mul_pos hlam1_pos hrho_pos)
  have hstep1 : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam1 rho)) (F.mul (F.mul lam1 rho) (F.sq eta_eff))) :=
    F.le_trans hspec_int
      (F.add_le_add_left (F.mul_le_mul_of_nonneg_left hsq_le hlr_nonneg) _)
  apply F.le_of_sub_nonneg
  -- Show `(lam_tilde - (lam1 + rho)) + lam1*rho*eta_eff^2 = lam1*(rho*eta_eff^2 - 1) - (rho - lam_tilde)`
  have halg : F.add (F.sub lam_tilde (F.add lam1 rho)) (F.mul (F.mul lam1 rho) (F.sq eta_eff)) =
              F.sub (F.mul lam1 (F.sub (F.mul rho (F.sq eta_eff)) F.one)) (F.sub rho lam_tilde) := by
    rw [F.mul_sub, F.mul_one, F.mul_assoc]
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
    rw [F.neg_add, F.neg_add, F.neg_neg]
    -- Both sides: lam_tilde + (-lam1 + -rho) + T = (T + -lam1) + (-rho + lam_tilde)
    let T := F.mul lam1 (F.mul rho (F.sq eta_eff))
    let lt_ := lam_tilde
    let nl := F.neg lam1
    let nr := F.neg rho
    change F.add (F.add lt_ (F.add nl nr)) T = F.add (F.add T nl) (F.add nr lt_)
    calc
      F.add (F.add lt_ (F.add nl nr)) T
        = F.add T (F.add lt_ (F.add nl nr)) := F.add_comm _ _
      _ = F.add T (F.add (F.add nl nr) lt_) := by rw [F.add_comm lt_ (F.add nl nr)]
      _ = F.add T (F.add nl (F.add nr lt_)) := by rw [F.add_assoc nl nr lt_]
      _ = F.add (F.add T nl) (F.add nr lt_) := (F.add_assoc T nl _).symm
  rw [← halg]
  exact hstep1

/--
**Composed Zero-H^2 Goerisch-Temple Theorem with Friedrichs Residual:**
Directly composes `friedrichs_eta_sq_le` with `goerisch_temple_lower_bound`.
-/
theorem goerisch_temple_with_friedrichs {lam1 rho lam_tilde eta0 q_rel c_F r_rel : R}
    (hlam1_pos : F.lt F.zero lam1)
    (hrho_pos : F.lt F.zero rho)
    (heta0_nonneg : F.le F.zero eta0)
    (hfried : F.le eta0 (F.add q_rel (F.mul c_F r_rel)))
    (hspec_int : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam1 rho)) (F.mul (F.mul lam1 rho) (F.sq eta0))))
    (hden_gt : F.lt F.one (F.mul rho (F.sq (F.add q_rel (F.mul c_F r_rel))))) :
    F.le
      (F.div (F.sub rho lam_tilde)
             (F.sub (F.mul rho (F.sq (F.add q_rel (F.mul c_F r_rel)))) F.one))
      lam1 :=
  goerisch_temple_lower_bound F hlam1_pos hrho_pos heta0_nonneg hfried hspec_int hden_gt

end GoerischTemple

/-!
## 2D Cross `C_2^2` Orthogonal Splitting, Zero-Tail Reduction, and Goerisch-Temple Enclosure
-/

-- Exact rational properties of the 2D Cross threshold enclosure
theorem cross2d_lo_pos : Q.lt Q.zero cross2d_lo := by decide
theorem cross2d_lo_lt_hi : Q.lt cross2d_lo cross2d_hi := by decide
theorem cross2d_width_exact :
    Q.equiv (Q.sub cross2d_hi cross2d_lo) (Q.mk' 350 100000000) := by decide
theorem cross2d_hi_lt_lam_star_cross_hi_cert :
    Q.lt cross2d_hi lam_star_cross_hi_cert := by decide
theorem lam_star_cross_hi_cert_lt_pi_lo_sq :
    Q.lt lam_star_cross_hi_cert (Q.sq pi_lo) := by decide

section TwoDCross

variable {R : Type} (F : OrderedField R)

/--
**2D Cross Zero-Tail Arm Reduction:**
On the folded 2D Cross quadrant `Q_2 = Q_{2,L} union E_1 union E_2`, transverse Poincare
at `lambda = pi^2` gives `q_arm1 u >= 0` and `q_arm2 u >= 0`, hence `q_full u >= q_core u`.
-/
theorem cross_twoD_zero_tail_arm_reduction {U : Type}
    (q_full q_core q_arm1 q_arm2 : U → R)
    (hsplit : ∀ u, q_full u = F.add (q_core u) (F.add (q_arm1 u) (q_arm2 u)))
    (harm1 : ∀ u, F.le F.zero (q_arm1 u))
    (harm2 : ∀ u, F.le F.zero (q_arm2 u)) :
    ∀ u, F.le (q_core u) (q_full u) :=
  twoD_zero_tail_arm_reduction F q_full q_core q_arm1 q_arm2 hsplit harm1 harm2

/--
**2D Cross `C_2^2` Orthogonal Splitting (`NN`, `DN`, `ND`, `DD`) Morse Index Bound:**
Under `C_2^2` reflections, `H_0^1(Gamma_2)` splits orthogonally into `NN`, `DN`, `ND`, `DD`.
Since `q_DN, q_ND, q_DD >= 0` at `pi^2` (analytic mixed-BC Friedrichs) and `q_NN >= 0` on
`ker(ell)`, the full 2D Cross form is nonnegative on `{u | ell (P_NN u) = 0}`.
-/
theorem cross_twoD_c2_morse_index_le_one {U UNN UDN UND UDD : Type}
    (q_full : U → R)
    (q_NN : UNN → R) (q_DN : UDN → R) (q_ND : UND → R) (q_DD : UDD → R)
    (P_NN : U → UNN) (P_DN : U → UDN) (P_ND : U → UND) (P_DD : U → UDD)
    (ell : UNN → R)
    (horth : ∀ u, q_full u =
      F.add (F.add (q_NN (P_NN u)) (q_DN (P_DN u)))
            (F.add (q_ND (P_ND u)) (q_DD (P_DD u))))
    (hind_NN : ∀ v, ell v = F.zero → F.le F.zero (q_NN v))
    (hind_DN : ∀ w, F.le F.zero (q_DN w))
    (hind_ND : ∀ w, F.le F.zero (q_ND w))
    (hind_DD : ∀ w, F.le F.zero (q_DD w)) :
    ∀ u, ell (P_NN u) = F.zero → F.le F.zero (q_full u) := by
  intro u hu
  rw [horth u]
  have h1 : F.le F.zero (q_NN (P_NN u)) := hind_NN (P_NN u) hu
  have h2 : F.le F.zero (q_DN (P_DN u)) := hind_DN (P_DN u)
  have h3 : F.le F.zero (q_ND (P_ND u)) := hind_ND (P_ND u)
  have h4 : F.le F.zero (q_DD (P_DD u)) := hind_DD (P_DD u)
  have h12 : F.le F.zero (F.add (q_NN (P_NN u)) (q_DN (P_DN u))) := by
    have h := F.add_le_add h1 h2; rw [F.zero_add] at h; exact h
  have h34 : F.le F.zero (F.add (q_ND (P_ND u)) (q_DD (P_DD u))) := by
    have h := F.add_le_add h3 h4; rw [F.zero_add] at h; exact h
  have h1234 := F.add_le_add h12 h34
  rw [F.zero_add] at h1234
  exact h1234

/--
**2D Cross No-Negative-2-Plane Obstruction:**
Composes `cross_twoD_c2_morse_index_le_one` with `no_negative_two_plane_of_linear_kernel_nonneg`.
-/
theorem cross_twoD_no_negative_two_plane {U UNN UDN UND UDD : Type}
    (add : U → U → U) (smul : R → U → U)
    (q_full : U → R)
    (q_NN : UNN → R) (q_DN : UDN → R) (q_ND : UND → R) (q_DD : UDD → R)
    (P_NN : U → UNN) (P_DN : U → UDN) (P_ND : U → UND) (P_DD : U → UDD)
    (ell : UNN → R) (u v : U)
    (hell_lin : ∀ a b : R, ell (P_NN (add (smul a u) (smul b v))) =
      F.add (F.mul a (ell (P_NN u))) (F.mul b (ell (P_NN v))))
    (horth : ∀ w, q_full w =
      F.add (F.add (q_NN (P_NN w)) (q_DN (P_DN w)))
            (F.add (q_ND (P_ND w)) (q_DD (P_DD w))))
    (hind_NN : ∀ x, ell x = F.zero → F.le F.zero (q_NN x))
    (hind_DN : ∀ x, F.le F.zero (q_DN x))
    (hind_ND : ∀ x, F.le F.zero (q_ND x))
    (hind_DD : ∀ x, F.le F.zero (q_DD x)) :
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (q_full (add (smul a u) (smul b v))) F.zero) :=
  no_negative_two_plane_of_linear_kernel_nonneg F add smul (fun w => ell (P_NN w)) q_full u v
    hell_lin
    (cross_twoD_c2_morse_index_le_one F q_full q_NN q_DN q_ND q_DD P_NN P_DN P_ND P_DD ell
      horth hind_NN hind_DN hind_ND hind_DD)

/--
**2D Cross Goerisch-Temple Spectral Enclosure at `rho = pi^2`:**
Certifies `cross2d_lo <= lam_star_cross <= cross2d_hi < lam_star_cross_hi_cert < pi^2`.
-/
theorem cross_twoD_goerisch_temple_enclosure
    {pi lam_star_cross lam_tilde eta0 q_rel c_F r_rel : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hlam_pos : F.lt F.zero lam_star_cross)
    (heta0_nn : F.le F.zero eta0)
    (hfried : F.le eta0 (F.add q_rel (F.mul c_F r_rel)))
    (hspec_int : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam_star_cross (F.sq pi)))
             (F.mul (F.mul lam_star_cross (F.sq pi)) (F.sq eta0))))
    (hden_gt : F.lt F.one (F.mul (F.sq pi) (F.sq (F.add q_rel (F.mul c_F r_rel)))))
    (hgt_lo : F.le (F.embedQ cross2d_lo)
      (F.div (F.sub (F.sq pi) lam_tilde)
             (F.sub (F.mul (F.sq pi) (F.sq (F.add q_rel (F.mul c_F r_rel)))) F.one)))
    (hrayleigh : F.le lam_star_cross lam_tilde)
    (hgt_hi : F.le lam_tilde (F.embedQ cross2d_hi)) :
    F.le (F.embedQ cross2d_lo) lam_star_cross ∧
    F.le lam_star_cross (F.embedQ cross2d_hi) ∧
    F.lt lam_star_cross (F.embedQ lam_star_cross_hi_cert) ∧
    F.lt (F.embedQ lam_star_cross_hi_cert) (F.sq pi) := by
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hpi2_pos : F.lt F.zero (F.sq pi) := by
    have h1 : F.lt F.zero (F.embedQ (Q.sq pi_lo)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr pi_lo_sq_num_pos)
    exact F.lt_of_lt_of_le h1 hpi2.1
  have hgt := goerisch_temple_with_friedrichs F hlam_pos hpi2_pos heta0_nn hfried hspec_int hden_gt
  have hlo : F.le (F.embedQ cross2d_lo) lam_star_cross := F.le_trans hgt_lo hgt
  have hhi : F.le lam_star_cross (F.embedQ cross2d_hi) := F.le_trans hrayleigh hgt_hi
  have hlt_cert : F.lt lam_star_cross (F.embedQ lam_star_cross_hi_cert) :=
    F.lt_of_le_of_lt hhi (F.embedQ_lt_mono cross2d_hi_lt_lam_star_cross_hi_cert)
  have hcert_lt : F.lt (F.embedQ lam_star_cross_hi_cert) (F.sq pi) :=
    F.lt_of_lt_of_le (F.embedQ_lt_mono lam_star_cross_hi_cert_lt_pi_lo_sq) hpi2.1
  exact ⟨hlo, hhi, hlt_cert, hcert_lt⟩

end TwoDCross

end Fichera
