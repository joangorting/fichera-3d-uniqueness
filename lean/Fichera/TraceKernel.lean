import Init
import Fichera.Rat

/-!
# Linear-Functional Negative-2-Plane Obstruction, Weighted Hardy Completion, and Canonical Gap Ratios

Contains:
1. Constructive linear-functional negative-2-plane obstruction
   (`no_negative_two_plane_of_linear_kernel_nonneg`): explicitly constructs a nontrivial
   linear combination `a • u + b • v` in `ker(ell)` without `Classical.choice`, showing
   no strictly negative 2-plane can exist whenever `Q >= 0` on `ker(ell)`.
2. Pointwise excited-space weighted Hardy completion of the square (`weighted_hardy_completion`):
   `U * u^2 <= W * (u + z*g)^2 + d * (z*g)^2` for `U = 1 / (1/W + 1/d) = W*d/(W+d)`.
3. Canonical outward-rounded spectral claims matching `claims.tsv` exactly, exact width-1 to
   width-2 scaling conversions, and certified Cross-to-Layer binding-gap ratio enclosure
   `5.4652 < Delta_Cross / Delta_Layer < 5.5239` in both `Q` and any `OrderedField R`.
-/

namespace Fichera

/-!
## 1. Constructive Linear-Functional Negative-2-Plane Obstruction
-/

section LinearObstruction

variable {R V : Type} (F : OrderedField R)

/--
**Constructive Witness in `ker(ell)`:**
Given any pair `u, v : V` and linear functional `ell : V -> R` on `span(u, v)`,
there exist scalars `a, b : R` with `a != 0` or `b != 0` such that
`ell (a • u + b • v) = 0`.
Uses only `F.eq_zero_or_ne_zero` (from `lt_trichotomy`), zero `Classical.choice`.
-/
theorem exists_nontrivial_in_linear_kernel
    (add : V → V → V) (smul : R → V → V) (ell : V → R) (u v : V)
    (hell_lin : ∀ a b : R, ell (add (smul a u) (smul b v)) =
      F.add (F.mul a (ell u)) (F.mul b (ell v))) :
    ∃ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) ∧ ell (add (smul a u) (smul b v)) = F.zero := by
  rcases F.eq_zero_or_ne_zero (ell u) with hu0 | hune
  · refine ⟨F.one, F.zero, Or.inl (F.ne_zero_of_pos F.zero_lt_one), ?_⟩
    rw [hell_lin F.one F.zero, hu0, F.mul_zero, F.zero_mul, F.zero_add]
  · refine ⟨ell v, F.neg (ell u), Or.inr ?_, ?_⟩
    · intro hneg
      have h0 : ell u = F.zero := by
        rw [← F.neg_neg (ell u), hneg, F.neg_zero]
      exact hune h0
    · rw [hell_lin (ell v) (F.neg (ell u)), F.neg_mul, F.mul_comm (ell v) (ell u),
          F.add_neg_cancel]

/--
**Linear-Functional Negative-2-Plane Obstruction:**
If `Q_form : V -> R` is nonnegative on `ker(ell)`, then for any `u, v : V` on whose span
`ell` acts linearly, there is NO strictly negative 2-plane spanned by `(u, v)`:
`¬ (∀ a b : R, (a ≠ 0 ∨ b ≠ 0) → Q_form (a • u + b • v) < 0)`.
-/
theorem no_negative_two_plane_of_linear_kernel_nonneg
    (add : V → V → V) (smul : R → V → V) (ell : V → R) (Q_form : V → R) (u v : V)
    (hell_lin : ∀ a b : R, ell (add (smul a u) (smul b v)) =
      F.add (F.mul a (ell u)) (F.mul b (ell v)))
    (hker : ∀ w : V, ell w = F.zero → F.le F.zero (Q_form w)) :
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_form (add (smul a u) (smul b v))) F.zero) := by
  intro hneg
  rcases exists_nontrivial_in_linear_kernel F add smul ell u v hell_lin with ⟨a, b, hne, hker_ab⟩
  have hnn : F.le F.zero (Q_form (add (smul a u) (smul b v))) := hker _ hker_ab
  have hlt : F.lt (Q_form (add (smul a u) (smul b v))) F.zero := hneg a b hne
  exact F.lt_irrefl F.zero (F.lt_of_le_of_lt hnn hlt)

end LinearObstruction

/-!
## 2. Pointwise Excited-Space Weighted Hardy Completion of the Square
-/

section WeightedHardy

variable {R : Type} (F : OrderedField R)

/-- Harmonic combination identity: `1 / (1/W + 1/d) = (W * d) / (W + d)` for `W, d > 0`. -/
theorem harmonic_weight_eq {W d : R}
    (hW : F.lt F.zero W) (hd : F.lt F.zero d) :
    F.div F.one (F.add (F.div F.one W) (F.div F.one d)) =
    F.div (F.mul W d) (F.add W d) := by
  have hW_ne : W ≠ F.zero := F.ne_zero_of_pos hW
  have hd_ne : d ≠ F.zero := F.ne_zero_of_pos hd
  have hWd_pos : F.lt F.zero (F.mul W d) := F.mul_pos hW hd
  have hWd_ne : F.mul W d ≠ F.zero := F.ne_zero_of_pos hWd_pos
  have hsum_pos : F.lt F.zero (F.add W d) := by
    have h := F.add_lt_add_of_lt_of_le hW (F.le_of_lt hd)
    rw [F.zero_add] at h; exact h
  have hsum_ne : F.add W d ≠ F.zero := F.ne_zero_of_pos hsum_pos
  rw [F.div_add_div hW_ne hd_ne, F.one_mul, F.one_mul, F.add_comm d W]
  unfold OrderedField.div
  rw [F.one_mul, F.inv_mul hsum_ne (by
    intro h
    have h1 := F.mul_inv_cancel (F.mul W d) hWd_ne
    rw [h, F.mul_zero] at h1
    exact F.lt_irrefl F.zero (h1 ▸ F.zero_lt_one))]
  rw [F.inv_inv hWd_ne, F.mul_comm]

/--
**Pointwise Excited-Space Hardy Completion of the Square:**
For `W > 0`, `d > 0`, and arbitrary scalars `u, z, g : R`, with
`U = 1 / (1/W + 1/d) = W*d/(W+d)`:
`U * u^2 <= W * (u + z*g)^2 + d * (z*g)^2`.
Algebraic proof: multiplying by `W + d > 0` reduces the difference to `((W + d)*t + W*u)^2 >= 0`
where `t = z * g`.
-/
theorem weighted_hardy_completion {W d : R} (u z g : R)
    (hW : F.lt F.zero W) (hd : F.lt F.zero d) :
    let U := F.div F.one (F.add (F.div F.one W) (F.div F.one d))
    F.le (F.mul U (F.sq u))
         (F.add (F.mul W (F.sq (F.add u (F.mul z g))))
                (F.mul d (F.sq (F.mul z g)))) := by
  intro U
  have hU : U = F.div (F.mul W d) (F.add W d) := harmonic_weight_eq F hW hd
  rw [hU]
  have hsum_pos : F.lt F.zero (F.add W d) := by
    have h := F.add_lt_add_of_lt_of_le hW (F.le_of_lt hd)
    rw [F.zero_add] at h; exact h
  have hsum_ne : F.add W d ≠ F.zero := F.ne_zero_of_pos hsum_pos
  let t := F.mul z g
  change F.le (F.mul (F.div (F.mul W d) (F.add W d)) (F.sq u))
              (F.add (F.mul W (F.sq (F.add u t))) (F.mul d (F.sq t)))
  apply F.le_of_mul_le_mul_of_pos_right hsum_pos
  -- LHS * (W + d) = (W * d) * u^2
  have hLHS : F.mul (F.mul (F.div (F.mul W d) (F.add W d)) (F.sq u)) (F.add W d) =
              F.mul (F.mul W d) (F.sq u) := by
    rw [F.mul_assoc, F.mul_comm (F.sq u) (F.add W d), ← F.mul_assoc,
        F.div_mul_cancel hsum_ne]
  rw [hLHS]
  -- Show RHS * (W + d) - (W * d) * u^2 = ((W + d) * t + W * u)^2 >= 0
  apply F.le_of_sub_nonneg
  have hident :
      F.sub (F.mul (F.add (F.mul W (F.sq (F.add u t))) (F.mul d (F.sq t))) (F.add W d))
            (F.mul (F.mul W d) (F.sq u)) =
      F.sq (F.add (F.mul (F.add W d) t) (F.mul W u)) := by
    -- Expand both sides into the 5 canonical monomials:
    -- m1 = W^2 u^2, m2 = W^2 t^2, m3 = 2 W^2 u t, m4 = W d t^2, m5 = 2 W d u t, m6 = d^2 t^2
    -- Note (W(u+t)^2 + d t^2)(W + d) = W^2(u+t)^2 + W d (u+t)^2 + W d t^2 + d^2 t^2
    --   = (W^2 u^2 + 2 W^2 u t + W^2 t^2) + (W d u^2 + 2 W d u t + W d t^2) + W d t^2 + d^2 t^2
    -- Subtracting W d u^2 leaves:
    --   W^2 u^2 + 2 W^2 u t + 2 W d u t + W^2 t^2 + 2 W d t^2 + d^2 t^2
    --   = (W u + (W + d) t)^2!
    -- Regroup as W(u+t)^2 + d t^2 = (W + d) t^2 + 2 W u t + W u^2.
    have hsq_add : ∀ x y : R,
        F.sq (F.add x y) = F.add (F.add (F.sq x) (F.add (F.mul x y) (F.mul x y))) (F.sq y) := by
      intro x y
      unfold OrderedField.sq
      rw [F.left_distrib, F.right_distrib, F.right_distrib, F.mul_comm y x]
      rw [F.add_assoc (F.mul x x), ← F.add_assoc (F.mul x y) (F.mul x y),
          ← F.add_assoc (F.mul x x)]
    -- Rewrite LHS first:
    -- (W*(u^2 + (ut + ut) + t^2) + d*t^2) * (W + d)
    -- = (W*u^2 + W*(ut + ut) + (W+d)*t^2) * (W + d)
    have hstep1 :
        F.add (F.mul W (F.sq (F.add u t))) (F.mul d (F.sq t)) =
        F.add (F.add (F.mul (F.add W d) (F.sq t))
                     (F.add (F.mul W (F.mul u t)) (F.mul W (F.mul u t))))
              (F.mul W (F.sq u)) := by
      rw [hsq_add u t, F.left_distrib, F.left_distrib, F.left_distrib, F.right_distrib]
      let a := F.mul W (F.sq u)
      let b := F.add (F.mul W (F.mul u t)) (F.mul W (F.mul u t))
      let c := F.mul W (F.sq t)
      let e := F.mul d (F.sq t)
      change F.add (F.add (F.add a b) c) e = F.add (F.add (F.add c e) b) a
      calc
        F.add (F.add (F.add a b) c) e
          = F.add (F.add a b) (F.add c e) := F.add_assoc _ _ _
        _ = F.add (F.add c e) (F.add a b) := F.add_comm _ _
        _ = F.add (F.add c e) (F.add b a) := by rw [F.add_comm a b]
        _ = F.add (F.add (F.add c e) b) a := (F.add_assoc _ _ _).symm
    rw [hstep1, F.right_distrib, F.right_distrib]
    -- Now LHS is:
    -- (((W+d)*t^2)*(W+d) + (W(ut)+W(ut))*(W+d) + (W*u^2)*(W+d)) - W*d*u^2
    -- Note (W*u^2)*(W+d) = (W*u)^2 + (W*d)*u^2!
    have hWu : F.mul (F.mul W (F.sq u)) (F.add W d) =
               F.add (F.sq (F.mul W u)) (F.mul (F.mul W d) (F.sq u)) := by
      rw [F.left_distrib]
      congr 1
      · unfold OrderedField.sq
        calc
          F.mul (F.mul W (F.mul u u)) W
            = F.mul W (F.mul (F.mul u u) W) := F.mul_assoc _ _ _
          _ = F.mul W (F.mul u (F.mul W u)) := by
              rw [F.mul_assoc u u W, F.mul_comm u W]
          _ = F.mul (F.mul W u) (F.mul W u) := (F.mul_assoc _ _ _).symm
      · rw [F.mul_assoc, F.mul_comm (F.sq u) d, ← F.mul_assoc]
    rw [hWu, ← F.add_assoc, F.add_sub_cancel]
    -- Now LHS is:
    -- (((W+d)*t^2)*(W+d) + (W(ut)+W(ut))*(W+d)) + (W*u)^2
    -- And RHS is:
    -- (((W+d)*t)^2 + (((W+d)*t)*(W*u) + ((W+d)*t)*(W*u))) + (W*u)^2
    rw [hsq_add (F.mul (F.add W d) t) (F.mul W u)]
    congr 1
    congr 1
    · unfold OrderedField.sq
      calc
        F.mul (F.mul (F.add W d) (F.mul t t)) (F.add W d)
          = F.mul (F.add W d) (F.mul (F.mul t t) (F.add W d)) := F.mul_assoc _ _ _
        _ = F.mul (F.add W d) (F.mul t (F.mul (F.add W d) t)) := by
            rw [F.mul_assoc t t (F.add W d), F.mul_comm t (F.add W d)]
        _ = F.mul (F.mul (F.add W d) t) (F.mul (F.add W d) t) := (F.mul_assoc _ _ _).symm
    · rw [F.right_distrib]
      have hcross : F.mul (F.mul W (F.mul u t)) (F.add W d) =
                    F.mul (F.mul (F.add W d) t) (F.mul W u) := by
        calc
          F.mul (F.mul W (F.mul u t)) (F.add W d)
            = F.mul (F.add W d) (F.mul W (F.mul u t)) := F.mul_comm _ _
          _ = F.mul (F.add W d) (F.mul (F.mul W u) t) := by rw [F.mul_assoc W u t]
          _ = F.mul (F.add W d) (F.mul t (F.mul W u)) := by rw [F.mul_comm (F.mul W u) t]
          _ = F.mul (F.mul (F.add W d) t) (F.mul W u) := (F.mul_assoc _ _ _).symm
      rw [hcross]
  rw [hident]
  exact F.sq_nonneg _

end WeightedHardy

/-!
## 3. Canonical Claims (`claims.tsv`) & Exact Cross-to-Layer Binding-Gap Ratio Arithmetic
-/

/-- Certified lower bound on the 2D L-bend threshold `lambda_*^Layer`: `9.17003220`. -/
def lbend_lo : Q := Q.mk' 917003220 100000000

/-- Certified upper bound on the 2D L-bend threshold `lambda_*^Layer`: `9.17005250`. -/
def lbend_hi : Q := Q.mk' 917005250 100000000

/-- Reference 2D L-bend benchmark interval `[9.1700507, 9.1700511]`. -/
def bench_2d_lo : Q := Q.mk' 91700507 10000000
def bench_2d_hi : Q := Q.mk' 91700511 10000000

/-- Certified lower bound on the 3D Layer ground state `lambda_1(Lambda)`: `8.91129100`. -/
def thmb_lo : Q := Q.mk' 891129100 100000000

/-- Certified upper bound on the 3D Layer ground state `lambda_1(Lambda)`: `8.91393762`. -/
def thmb_hi : Q := Q.mk' 891393762 100000000

/-- Certified lower bound on the 2D Cross threshold `lambda_*^Cross`: `6.51005150`. -/
def cross2d_lo : Q := Q.mk' 651005150 100000000

/-- Certified upper bound on the 2D Cross threshold `lambda_*^Cross`: `6.51005500`. -/
def cross2d_hi : Q := Q.mk' 651005500 100000000

/-- Self-certified rational upper bound on `lambda_*^Cross`: `65100551 / 10^7 = 6.5100551`. -/
def lam_star_cross_hi_cert : Q := Q.mk' 65100551 10000000

/-- Certified lower bound on the 3D Cross ground state `lambda_1(Gamma_3)`: `5.09542660`. -/
def cross3d_lo : Q := Q.mk' 509542660 100000000

/-- Certified upper bound on the 3D Cross ground state `lambda_1(Gamma_3)`: `5.09585860`. -/
def cross3d_hi : Q := Q.mk' 509585860 100000000

/-- Canonical outward-rounded lower endpoint of `Delta_Cross / Delta_Layer`: `5.4652`. -/
def gap_ratio_lo : Q := Q.mk' 54652 10000

/-- Canonical outward-rounded upper endpoint of `Delta_Cross / Delta_Layer`: `5.5239`. -/
def gap_ratio_hi : Q := Q.mk' 55239 10000

/-- Certified Layer binding-gap enclosure endpoints `[0.25609458, 0.25876150]`. -/
def delta_layer_lo : Q := Q.mk' 25609458 100000000
def delta_layer_hi : Q := Q.mk' 25876150 100000000

/-- Certified Cross binding-gap enclosure endpoints `[1.41419290, 1.41462840]`. -/
def delta_cross_lo : Q := Q.mk' 141419290 100000000
def delta_cross_hi : Q := Q.mk' 141462840 100000000

-- Exact rational proofs checked by `decide`
theorem delta_layer_lo_exact : Q.equiv (Q.sub lbend_lo thmb_hi) delta_layer_lo := by decide
theorem delta_layer_hi_exact : Q.equiv (Q.sub lbend_hi thmb_lo) delta_layer_hi := by decide
theorem delta_cross_lo_exact : Q.equiv (Q.sub cross2d_lo cross3d_hi) delta_cross_lo := by decide
theorem delta_cross_hi_exact : Q.equiv (Q.sub cross2d_hi cross3d_lo) delta_cross_hi := by decide

theorem delta_layer_lo_pos : Q.lt Q.zero delta_layer_lo := by decide
theorem delta_cross_lo_pos : Q.lt Q.zero delta_cross_lo := by decide

theorem gap_ratio_lower_Q :
    Q.lt (Q.mul gap_ratio_lo delta_layer_hi) delta_cross_lo := by decide

theorem gap_ratio_upper_Q :
    Q.lt delta_cross_hi (Q.mul gap_ratio_hi delta_layer_lo) := by decide

-- Exact width-1 to width-2 scaling conversions (factor 1/4)
theorem cross2d_width2_lo_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) cross2d_lo) (Q.mk' 1627512875 1000000000) := by decide

theorem cross2d_width2_hi_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) cross2d_hi) (Q.mk' 1627513750 1000000000) := by decide

theorem cross3d_width2_lo_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) cross3d_lo) (Q.mk' 1273856650 1000000000) := by decide

theorem cross3d_width2_hi_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) cross3d_hi) (Q.mk' 1273964650 1000000000) := by decide

theorem lbend_width2_lo_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) lbend_lo) (Q.mk' 2292508050 1000000000) := by decide

theorem lbend_width2_hi_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) lbend_hi) (Q.mk' 2292513125 1000000000) := by decide

theorem thmb_width2_lo_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) thmb_lo) (Q.mk' 2227822750 1000000000) := by decide

theorem thmb_width2_hi_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) thmb_hi) (Q.mk' 2228484405 1000000000) := by decide

theorem delta_layer_width2_lo_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) delta_layer_lo) (Q.mk' 64023645 1000000000) := by decide

theorem delta_layer_width2_hi_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) delta_layer_hi) (Q.mk' 64690375 1000000000) := by decide

theorem delta_cross_width2_lo_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) delta_cross_lo) (Q.mk' 353548225 1000000000) := by decide

theorem delta_cross_width2_hi_exact :
    Q.equiv (Q.mul (Q.mk' 1 4) delta_cross_hi) (Q.mk' 353657100 1000000000) := by decide

/-- Exact positive dilation invariance of any eigenvalue ratio: `(s * a) / (s * b) = a / b` for `s > 0`, `b > 0`. -/
theorem dilation_ratio_invariant {R : Type} (F : OrderedField R) {s a b : R}
    (hs : F.lt F.zero s) (hb : F.lt F.zero b) :
    F.div (F.mul s a) (F.mul s b) = F.div a b := by
  have hs_ne : s ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ hs)
  have hb_ne : b ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ hb)
  have hsb_pos : F.lt F.zero (F.mul s b) := F.mul_pos hs hb
  have hsb_ne : F.mul s b ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ hsb_pos)
  have hinv : F.inv (F.mul s b) = F.mul (F.inv s) (F.inv b) := by
    have hmul : F.mul (F.mul s b) (F.mul (F.inv s) (F.inv b)) = F.one := by
      calc F.mul (F.mul s b) (F.mul (F.inv s) (F.inv b))
          = F.mul (F.mul s (F.inv s)) (F.mul b (F.inv b)) := by
              rw [F.mul_assoc, ← F.mul_assoc b (F.inv s), F.mul_comm b (F.inv s),
                  F.mul_assoc (F.inv s) b, ← F.mul_assoc]
        _ = F.mul F.one F.one := by rw [F.mul_inv_cancel s hs_ne, F.mul_inv_cancel b hb_ne]
        _ = F.one := F.one_mul F.one
    calc F.inv (F.mul s b)
        = F.mul F.one (F.inv (F.mul s b)) := (F.one_mul _).symm
      _ = F.mul (F.inv (F.mul s b)) F.one := F.mul_comm _ _
      _ = F.mul (F.inv (F.mul s b)) (F.mul (F.mul s b) (F.mul (F.inv s) (F.inv b))) := by rw [hmul]
      _ = F.mul (F.mul (F.inv (F.mul s b)) (F.mul s b)) (F.mul (F.inv s) (F.inv b)) := (F.mul_assoc _ _ _).symm
      _ = F.mul (F.mul (F.mul s b) (F.inv (F.mul s b))) (F.mul (F.inv s) (F.inv b)) := by
            rw [F.mul_comm (F.inv (F.mul s b)) (F.mul s b)]
      _ = F.mul F.one (F.mul (F.inv s) (F.inv b)) := by rw [F.mul_inv_cancel (F.mul s b) hsb_ne]
      _ = F.mul (F.inv s) (F.inv b) := F.one_mul _
  change F.mul (F.mul s a) (F.inv (F.mul s b)) = F.mul a (F.inv b)
  rw [hinv]
  calc F.mul (F.mul s a) (F.mul (F.inv s) (F.inv b))
      = F.mul (F.mul s (F.inv s)) (F.mul a (F.inv b)) := by
          rw [F.mul_assoc, ← F.mul_assoc a (F.inv s), F.mul_comm a (F.inv s),
              F.mul_assoc (F.inv s) a, ← F.mul_assoc]
    _ = F.mul F.one (F.mul a (F.inv b)) := by rw [F.mul_inv_cancel s hs_ne]
    _ = F.mul a (F.inv b) := F.one_mul _

/--
**Certified Binding-Gap Enclosure, Complete Width-2 Conversion Dictionary, & Ratio in Any Ordered Field:**
Given any `lam_L_star in [lbend_lo, lbend_hi]`, `lam_L_1 in [thmb_lo, thmb_hi]`,
`lam_C_star in [cross2d_lo, cross2d_hi]`, `lam_C_1 in [cross3d_lo, cross3d_hi]`:
1. Unit-width binding gaps `Delta_Layer in [0.25609458, 0.25876150]` and
   `Delta_Cross in [1.41419290, 1.41462840]`.
2. Scale-invariant equal-width ratio `5.4652 < Delta_Cross / Delta_Layer < 5.5239` and exact
   dilation invariance `(s * Delta_Cross) / (s * Delta_Layer) = Delta_Cross / Delta_Layer` for all `s > 0`.
3. Complete width-2 (`1/4 x`) Table 1 conversions for all six Layer and Cross quantities
   (planar threshold, 3D ground state, and binding gap).
-/
theorem certified_binding_gap_ratio {R : Type} (F : OrderedField R)
    {lam_L_star lam_L_1 lam_C_star lam_C_1 : R}
    (hL_star_lo : F.le (F.embedQ lbend_lo) lam_L_star)
    (hL_star_hi : F.le lam_L_star (F.embedQ lbend_hi))
    (hL_1_lo : F.le (F.embedQ thmb_lo) lam_L_1)
    (hL_1_hi : F.le lam_L_1 (F.embedQ thmb_hi))
    (hC_star_lo : F.le (F.embedQ cross2d_lo) lam_C_star)
    (hC_star_hi : F.le lam_C_star (F.embedQ cross2d_hi))
    (hC_1_lo : F.le (F.embedQ cross3d_lo) lam_C_1)
    (hC_1_hi : F.le lam_C_1 (F.embedQ cross3d_hi)) :
    let dL := F.sub lam_L_star lam_L_1
    let dC := F.sub lam_C_star lam_C_1
    let q := F.embedQ (Q.mk' 1 4)
    (F.le (F.embedQ delta_layer_lo) dL ∧ F.le dL (F.embedQ delta_layer_hi)) ∧
    (F.le (F.embedQ delta_cross_lo) dC ∧ F.le dC (F.embedQ delta_cross_hi)) ∧
    (F.lt (F.embedQ gap_ratio_lo) (F.div dC dL) ∧
     F.lt (F.div dC dL) (F.embedQ gap_ratio_hi)) ∧
    (∀ s : R, F.lt F.zero s → F.div (F.mul s dC) (F.mul s dL) = F.div dC dL) ∧
    (F.le (F.embedQ (Q.mk' 2292508050 1000000000)) (F.mul q lam_L_star) ∧
     F.le (F.mul q lam_L_star) (F.embedQ (Q.mk' 2292513125 1000000000))) ∧
    (F.le (F.embedQ (Q.mk' 2227822750 1000000000)) (F.mul q lam_L_1) ∧
     F.le (F.mul q lam_L_1) (F.embedQ (Q.mk' 2228484405 1000000000))) ∧
    (F.le (F.embedQ (Q.mk' 64023645 1000000000)) (F.mul q dL) ∧
     F.le (F.mul q dL) (F.embedQ (Q.mk' 64690375 1000000000))) ∧
    (F.le (F.embedQ (Q.mk' 1627512875 1000000000)) (F.mul q lam_C_star) ∧
     F.le (F.mul q lam_C_star) (F.embedQ (Q.mk' 1627513750 1000000000))) ∧
    (F.le (F.embedQ (Q.mk' 1273856650 1000000000)) (F.mul q lam_C_1) ∧
     F.le (F.mul q lam_C_1) (F.embedQ (Q.mk' 1273964650 1000000000))) ∧
    (F.le (F.embedQ (Q.mk' 353548225 1000000000)) (F.mul q dC) ∧
     F.le (F.mul q dC) (F.embedQ (Q.mk' 353657100 1000000000))) := by
  intro dL dC q
  have hdL_lo : F.le (F.embedQ delta_layer_lo) dL := by
    rw [← F.embedQ_equiv delta_layer_lo_exact, F.embedQ_sub]
    exact F.sub_le_sub hL_star_lo hL_1_hi
  have hdL_hi : F.le dL (F.embedQ delta_layer_hi) := by
    rw [← F.embedQ_equiv delta_layer_hi_exact, F.embedQ_sub]
    exact F.sub_le_sub hL_star_hi hL_1_lo
  have hdC_lo : F.le (F.embedQ delta_cross_lo) dC := by
    rw [← F.embedQ_equiv delta_cross_lo_exact, F.embedQ_sub]
    exact F.sub_le_sub hC_star_lo hC_1_hi
  have hdC_hi : F.le dC (F.embedQ delta_cross_hi) := by
    rw [← F.embedQ_equiv delta_cross_hi_exact, F.embedQ_sub]
    exact F.sub_le_sub hC_star_hi hC_1_lo
  have hdL_lo_pos : F.lt F.zero (F.embedQ delta_layer_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono delta_layer_lo_pos
  have hdL_pos : F.lt F.zero dL := F.lt_of_lt_of_le hdL_lo_pos hdL_lo
  have hr_lo_nn : F.le F.zero (F.embedQ gap_ratio_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hr_hi_nn : F.le F.zero (F.embedQ gap_ratio_hi) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hratio_lo : F.lt (F.embedQ gap_ratio_lo) (F.div dC dL) := by
    apply F.lt_div_of_mul_lt hdL_pos
    have h1 : F.le (F.mul (F.embedQ gap_ratio_lo) dL)
                   (F.mul (F.embedQ gap_ratio_lo) (F.embedQ delta_layer_hi)) :=
      F.mul_le_mul_of_nonneg_left hdL_hi hr_lo_nn
    have h2 : F.lt (F.mul (F.embedQ gap_ratio_lo) (F.embedQ delta_layer_hi))
                   (F.embedQ delta_cross_lo) := by
      rw [← F.embedQ_mul]; exact F.embedQ_lt_mono gap_ratio_lower_Q
    exact F.lt_of_le_of_lt h1 (F.lt_of_lt_of_le h2 hdC_lo)
  have hratio_hi : F.lt (F.div dC dL) (F.embedQ gap_ratio_hi) := by
    apply F.div_lt_of_lt_mul hdL_pos
    have h1 : F.lt (F.embedQ delta_cross_hi)
                   (F.mul (F.embedQ gap_ratio_hi) (F.embedQ delta_layer_lo)) := by
      rw [← F.embedQ_mul]; exact F.embedQ_lt_mono gap_ratio_upper_Q
    have h2 : F.le (F.mul (F.embedQ gap_ratio_hi) (F.embedQ delta_layer_lo))
                   (F.mul (F.embedQ gap_ratio_hi) dL) :=
      F.mul_le_mul_of_nonneg_left hdL_lo hr_hi_nn
    exact F.lt_of_le_of_lt hdC_hi (F.lt_of_lt_of_le h1 h2)
  have hq_nn : F.le F.zero q := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  refine ⟨⟨hdL_lo, hdL_hi⟩, ⟨hdC_lo, hdC_hi⟩, ⟨hratio_lo, hratio_hi⟩,
          fun s hs => dilation_ratio_invariant F hs hdL_pos,
          ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← F.embedQ_equiv lbend_width2_lo_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hL_star_lo hq_nn
  · rw [← F.embedQ_equiv lbend_width2_hi_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hL_star_hi hq_nn
  · rw [← F.embedQ_equiv thmb_width2_lo_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hL_1_lo hq_nn
  · rw [← F.embedQ_equiv thmb_width2_hi_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hL_1_hi hq_nn
  · rw [← F.embedQ_equiv delta_layer_width2_lo_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hdL_lo hq_nn
  · rw [← F.embedQ_equiv delta_layer_width2_hi_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hdL_hi hq_nn
  · rw [← F.embedQ_equiv cross2d_width2_lo_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hC_star_lo hq_nn
  · rw [← F.embedQ_equiv cross2d_width2_hi_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hC_star_hi hq_nn
  · rw [← F.embedQ_equiv cross3d_width2_lo_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hC_1_lo hq_nn
  · rw [← F.embedQ_equiv cross3d_width2_hi_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hC_1_hi hq_nn
  · rw [← F.embedQ_equiv delta_cross_width2_lo_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hdC_lo hq_nn
  · rw [← F.embedQ_equiv delta_cross_width2_hi_exact, F.embedQ_mul]
    exact F.mul_le_mul_of_nonneg_left hdC_hi hq_nn

end Fichera
