import Init
import Fichera.Rat
import Fichera.TraceKernel

/-!
# 3D Truncated-Arm Riccati Supersolution, CR Index Transfer, and Dual-Geometry Certificates

Contains:
1. Abstract ordered-field proof of the two-term exponential Riccati supersolution
   `y' + y^2 + c_R * e - d_R * e^2 <= 0` and denominator-sharpened potential bound
   `c_R * e / (1 + e0 * e) <= c_R * e - d_R * e^2` for all `e in (0, 1]`.
2. Abstract square-root-free Young / Cauchy-Schwarz CR projection index-transfer lemma
   proving `M(u) <= (1/s + eps) * A(u)` and `A(u) - M(u) >= (1 - (1/s + eps)) * A(u)`.
3. Unified ordered-field dual-geometry certification theorem + kernel-checked exact rational
   certificates (zero floats!) for BOTH:
   - Primary geometry   `(R = 2.0, delta = 0.5, n = 12, s = 103/100)`
   - Secondary geometry `(R = 2.5, delta = 0.5, n = 12, s = 41/40)`
   using only the self-certified rational upper bound `lam_star_hi_cert = 91700526 / 10^7`.
-/

namespace Fichera

section RiccatiAlgebra

variable {R : Type} (F : OrderedField R)

/--
**Denominator-Sharpened Potential Upper Bound:**
For `c_R >= 0`, `e0 >= 0`, and `0 <= e <= 1`, setting `d_R = c_R * e0 / (1 + e0)`:
`c_R * e / (1 + e0 * e) <= c_R * e - d_R * e^2`.
-/
theorem potential_denom_upper_bound {c_R e0 e : R}
    (hc : F.le F.zero c_R) (he0 : F.le F.zero e0)
    (he_nonneg : F.le F.zero e) (he_le_one : F.le e F.one) :
    F.le
      (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))
      (F.sub (F.mul c_R e)
             (F.mul (F.div (F.mul c_R e0) (F.add F.one e0)) (F.sq e))) := by
  have he0e_nonneg : F.le F.zero (F.mul e0 e) := F.mul_nonneg he0 he_nonneg
  have he0e_le_e0 : F.le (F.mul e0 e) e0 := by
    have h := F.mul_le_mul_of_nonneg_left he_le_one he0
    rw [F.mul_one] at h
    exact h
  have h1e0e_pos : F.lt F.zero (F.add F.one (F.mul e0 e)) := by
    have h := F.add_lt_add_of_lt_of_le F.zero_lt_one he0e_nonneg
    rw [F.zero_add] at h
    exact h
  have h1e0e_le_1e0 : F.le (F.add F.one (F.mul e0 e)) (F.add F.one e0) :=
    F.add_le_add_left he0e_le_e0 F.one
  have h1e0_pos : F.lt F.zero (F.add F.one e0) :=
    F.lt_of_lt_of_le h1e0e_pos h1e0e_le_1e0
  -- Identity: c_R*e - c_R*e/(1 + e0*e) = (c_R*e0*e^2)/(1 + e0*e)
  have hident : F.sub (F.mul c_R e) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e))) =
                F.div (F.mul (F.mul c_R e0) (F.sq e)) (F.add F.one (F.mul e0 e)) := by
    have hne : F.add F.one (F.mul e0 e) ≠ F.zero := F.ne_zero_of_pos h1e0e_pos
    apply F.le_antisymm
    · apply F.le_of_mul_le_mul_of_pos_right h1e0e_pos
      rw [F.sub_mul, F.div_mul_cancel hne, F.div_mul_cancel hne,
          F.left_distrib, F.mul_one, F.add_comm, F.add_sub_cancel]
      unfold OrderedField.sq
      have heq : F.mul (F.mul c_R e) (F.mul e0 e) = F.mul (F.mul c_R e0) (F.mul e e) := by
        calc
          F.mul (F.mul c_R e) (F.mul e0 e)
            = F.mul c_R (F.mul e (F.mul e0 e)) := F.mul_assoc _ _ _
          _ = F.mul c_R (F.mul e0 (F.mul e e)) := by
              rw [← F.mul_assoc e e0 e, F.mul_comm e e0, F.mul_assoc e0 e e]
          _ = F.mul (F.mul c_R e0) (F.mul e e) := (F.mul_assoc _ _ _).symm
      rw [heq]
      exact F.le_refl _
    · apply F.le_of_mul_le_mul_of_pos_right h1e0e_pos
      rw [F.sub_mul, F.div_mul_cancel hne, F.div_mul_cancel hne,
          F.left_distrib, F.mul_one, F.add_comm, F.add_sub_cancel]
      unfold OrderedField.sq
      have heq : F.mul (F.mul c_R e) (F.mul e0 e) = F.mul (F.mul c_R e0) (F.mul e e) := by
        calc
          F.mul (F.mul c_R e) (F.mul e0 e)
            = F.mul c_R (F.mul e (F.mul e0 e)) := F.mul_assoc _ _ _
          _ = F.mul c_R (F.mul e0 (F.mul e e)) := by
              rw [← F.mul_assoc e e0 e, F.mul_comm e e0, F.mul_assoc e0 e e]
          _ = F.mul (F.mul c_R e0) (F.mul e e) := (F.mul_assoc _ _ _).symm
      rw [heq]
      exact F.le_refl _
  -- Since 0 <= c_R*e0*e^2 and 0 < 1 + e0*e <= 1 + e0:
  -- d_R*e^2 = (c_R*e0*e^2)/(1 + e0) <= (c_R*e0*e^2)/(1 + e0*e) = c_R*e - c_R*e/(1 + e0*e)
  have hnum_nonneg : F.le F.zero (F.mul (F.mul c_R e0) (F.sq e)) :=
    F.mul_nonneg (F.mul_nonneg hc he0) (F.sq_nonneg e)
  have hdiv_le : F.le (F.div (F.mul (F.mul c_R e0) (F.sq e)) (F.add F.one e0))
                      (F.div (F.mul (F.mul c_R e0) (F.sq e)) (F.add F.one (F.mul e0 e))) :=
    F.div_le_div_of_nonneg_left hnum_nonneg h1e0e_pos h1e0e_le_1e0
  have hmul_div : F.mul (F.div (F.mul c_R e0) (F.add F.one e0)) (F.sq e) =
                  F.div (F.mul (F.mul c_R e0) (F.sq e)) (F.add F.one e0) := by
    unfold OrderedField.div
    rw [F.mul_assoc, F.mul_comm (F.inv (F.add F.one e0)) (F.sq e), ← F.mul_assoc]
  rw [hmul_div]
  rw [← hident] at hdiv_le
  -- From A <= B - C, deduce C <= B - A
  apply F.le_of_sub_nonneg
  have h1 := F.sub_nonneg_of_le hdiv_le
  -- (B - C) - A = (B - A) - C
  have hrearr : F.sub (F.sub (F.mul c_R e) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e))))
                      (F.div (F.mul (F.mul c_R e0) (F.sq e)) (F.add F.one e0)) =
                F.sub (F.sub (F.mul c_R e) (F.div (F.mul (F.mul c_R e0) (F.sq e)) (F.add F.one e0)))
                      (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e))) := by
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
    rw [F.add_assoc, F.add_comm (F.neg (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))),
        ← F.add_assoc]
  rw [← hrearr]
  exact h1

/--
**Two-Term Exponential Riccati Supersolution Algebraic Lemma:**
For `gamma > 0`, `a1 >= 0`, `a2 >= 0`, `c_R, d_R`, and `e in (0, 1]` (`e = exp(-2*gamma*(t-R))`),
setting `y = a1 * e + a2 * e^2` and `y' = -(2*gamma*a1*e + 4*gamma*a2*e^2)`:
If `c_R <= 2*gamma*a1` and `(a1 + a2)^2 <= 4*gamma*a2 + d_R`, then
`y' + y^2 + c_R * e - d_R * e^2 <= 0`.
-/
theorem riccati_two_term_supersolution {gamma a1 a2 c_R d_R e : R}
    (ha1 : F.le F.zero a1) (ha2 : F.le F.zero a2)
    (he_nonneg : F.le F.zero e) (he_le_one : F.le e F.one)
    (hc1 : F.le c_R (F.mul (F.mul (F.embedNat 2) gamma) a1))
    (hc2 : F.le (F.sq (F.add a1 a2)) (F.add (F.mul (F.mul (F.embedNat 4) gamma) a2) d_R)) :
    let y := F.add (F.mul a1 e) (F.mul a2 (F.sq e))
    let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e)
                           (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e)))
    F.le (F.sub (F.add (F.add y' (F.sq y)) (F.mul c_R e)) (F.mul d_R (F.sq e))) F.zero := by
  intro y y'
  -- Step 1: Bound y <= (a1 + a2) * e because e^2 <= e for 0 <= e <= 1
  have he2_le_e : F.le (F.sq e) e := by
    unfold OrderedField.sq
    have h := F.mul_le_mul_of_nonneg_left he_le_one he_nonneg
    rw [F.mul_one] at h
    exact h
  have hy_nonneg : F.le F.zero y := by
    have h1 := F.mul_nonneg ha1 he_nonneg
    have h2 := F.mul_nonneg ha2 (F.sq_nonneg e)
    have h := F.add_le_add h1 h2
    rw [F.zero_add] at h
    exact h
  have hy_le : F.le y (F.mul (F.add a1 a2) e) := by
    rw [F.right_distrib]
    exact F.add_le_add_left (F.mul_le_mul_of_nonneg_left he2_le_e ha2) (F.mul a1 e)
  -- Step 2: Therefore y^2 <= (a1 + a2)^2 * e^2
  have hy2_le : F.le (F.sq y) (F.mul (F.sq (F.add a1 a2)) (F.sq e)) := by
    have hsq := F.sq_le_sq_of_nonneg hy_nonneg hy_le
    have hprod : F.sq (F.mul (F.add a1 a2) e) = F.mul (F.sq (F.add a1 a2)) (F.sq e) := by
      unfold OrderedField.sq
      calc
        F.mul (F.mul (F.add a1 a2) e) (F.mul (F.add a1 a2) e)
          = F.mul (F.add a1 a2) (F.mul e (F.mul (F.add a1 a2) e)) := F.mul_assoc _ _ _
        _ = F.mul (F.add a1 a2) (F.mul (F.add a1 a2) (F.mul e e)) := by
            rw [← F.mul_assoc e (F.add a1 a2) e, F.mul_comm e (F.add a1 a2), F.mul_assoc]
        _ = F.mul (F.mul (F.add a1 a2) (F.add a1 a2)) (F.mul e e) := (F.mul_assoc _ _ _).symm
    rw [hprod] at hsq
    exact hsq
  -- Step 3: Combine c_R * e <= 2*gamma*a1 * e and (a1+a2)^2 * e^2 <= (4*gamma*a2 + d_R) * e^2
  have ht1 : F.le (F.mul c_R e) (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e) :=
    F.mul_le_mul_of_nonneg_right hc1 he_nonneg
  have ht2 : F.le (F.sq y)
      (F.add (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e)) (F.mul d_R (F.sq e))) := by
    have h := F.mul_le_mul_of_nonneg_right hc2 (F.sq_nonneg e)
    rw [F.right_distrib] at h
    exact F.le_trans hy2_le h
  -- Step 4: Add ht1 and ht2 to get y^2 + c_R*e <= 2*gamma*a1*e + 4*gamma*a2*e^2 + d_R*e^2
  have hsum : F.le (F.add (F.sq y) (F.mul c_R e))
                   (F.add (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e)
                                 (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e)))
                          (F.mul d_R (F.sq e))) := by
    have h := F.add_le_add ht2 ht1
    -- Reorder LHS and RHS via add_comm/add_assoc
    have hR : F.add (F.add (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e))
                           (F.mul d_R (F.sq e)))
                    (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e) =
              F.add (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e)
                           (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e)))
                    (F.mul d_R (F.sq e)) := by
      let u1 := F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e
      let u2 := F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e)
      let u3 := F.mul d_R (F.sq e)
      change F.add (F.add u2 u3) u1 = F.add (F.add u1 u2) u3
      rw [F.add_comm (F.add u2 u3) u1, ← F.add_assoc u1 u2 u3]
    rw [hR] at h
    exact h
  -- Subtract (2*gamma*a1*e + 4*gamma*a2*e^2) and d_R*e^2
  let P := F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e)
                 (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e))
  have hsub := F.sub_nonneg_of_le hsum
  -- 0 <= (P + d_R*e^2) - (y^2 + c_R*e)  =>  (-P + y^2 + c_R*e) - d_R*e^2 <= 0
  have hneg := F.neg_le_neg hsub
  rw [F.neg_zero] at hneg
  have heq_goal : F.neg (F.sub (F.add P (F.mul d_R (F.sq e))) (F.add (F.sq y) (F.mul c_R e))) =
                  F.sub (F.add (F.add (F.neg P) (F.sq y)) (F.mul c_R e)) (F.mul d_R (F.sq e)) := by
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add, F.neg_add, F.neg_neg]
    let A := F.neg P
    let B := F.neg (F.mul d_R (F.sq e))
    let C := F.sq y
    let D := F.mul c_R e
    change F.add (F.add A B) (F.add C D) = F.add (F.add (F.add A C) D) B
    calc
      F.add (F.add A B) (F.add C D)
        = F.add A (F.add B (F.add C D)) := F.add_assoc _ _ _
      _ = F.add A (F.add (F.add C D) B) := by rw [F.add_comm B (F.add C D)]
      _ = F.add (F.add A (F.add C D)) B := (F.add_assoc _ _ _).symm
      _ = F.add (F.add (F.add A C) D) B := by rw [← F.add_assoc A C D]
  rw [heq_goal] at hneg
  exact hneg

/--
**Complete Half-Line Riccati Supersolution Inequality:**
Combines `potential_denom_upper_bound` and `riccati_two_term_supersolution` to prove
`y' + y^2 + c_R * e / (1 + e0 * e) <= 0` for all `e in (0, 1]`.
-/
theorem riccati_halfline_complete {gamma a1 a2 c_R e0 e : R}
    (hc : F.le F.zero c_R) (he0 : F.le F.zero e0)
    (ha1 : F.le F.zero a1) (ha2 : F.le F.zero a2)
    (he_nonneg : F.le F.zero e) (he_le_one : F.le e F.one)
    (hc1 : F.le c_R (F.mul (F.mul (F.embedNat 2) gamma) a1))
    (hc2 : F.le (F.sq (F.add a1 a2))
                (F.add (F.mul (F.mul (F.embedNat 4) gamma) a2)
                       (F.div (F.mul c_R e0) (F.add F.one e0)))) :
    let y := F.add (F.mul a1 e) (F.mul a2 (F.sq e))
    let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) a1) e)
                           (F.mul (F.mul (F.mul (F.embedNat 4) gamma) a2) (F.sq e)))
    F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))) F.zero := by
  intro y y'
  let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
  have hpot := potential_denom_upper_bound F hc he0 he_nonneg he_le_one
  have hric := riccati_two_term_supersolution F ha1 ha2 he_nonneg he_le_one hc1 hc2
  have hstep : F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e))))
                    (F.add (F.add y' (F.sq y)) (F.sub (F.mul c_R e) (F.mul d_R (F.sq e)))) :=
    F.add_le_add_left hpot (F.add y' (F.sq y))
  have hassoc : F.add (F.add y' (F.sq y)) (F.sub (F.mul c_R e) (F.mul d_R (F.sq e))) =
                F.sub (F.add (F.add y' (F.sq y)) (F.mul c_R e)) (F.mul d_R (F.sq e)) := by
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, ← F.add_assoc]
  rw [hassoc] at hstep
  exact F.le_trans hstep hric

end RiccatiAlgebra

/-!
## Square-Root-Free Crouzeix-Raviart Projection Index-Transfer Lemma
-/

section CRIndexTransfer

variable {R : Type} (F : OrderedField R)

/--
**Quadratic-Form Young Inequality (Zero Square Roots):**
For any symmetric nonnegative quadratic form `m` (characterized by `m(alpha*x - y) >= 0`),
for every `alpha > 0`:
`m_sum <= (1 + alpha) * m1 + (1 + alpha^{-1}) * m2`
whenever `m_sum = m1 + 2*cross + m2` and `0 <= alpha^2 * m1 - 2*alpha*cross + m2`.
-/
theorem quadratic_young_ineq {m1 m2 cross alpha : R}
    (halpha : F.lt F.zero alpha)
    (hpsd : F.le F.zero
      (F.add (F.sub (F.mul (F.sq alpha) m1) (F.mul (F.mul (F.embedNat 2) alpha) cross)) m2)) :
    F.le (F.add (F.add m1 (F.mul (F.embedNat 2) cross)) m2)
         (F.add (F.mul (F.add F.one alpha) m1)
                (F.mul (F.add F.one (F.inv alpha)) m2)) := by
  have hinv_pos : F.lt F.zero (F.inv alpha) := F.inv_pos halpha
  have hne : alpha ≠ F.zero := F.ne_zero_of_pos halpha
  -- Divide hpsd by alpha > 0: 0 <= alpha*m1 - 2*cross + alpha^{-1}*m2
  have hdiv := F.mul_le_mul_of_nonneg_right hpsd (F.le_of_lt hinv_pos)
  rw [F.zero_mul, F.right_distrib, F.sub_mul] at hdiv
  have ht1 : F.mul (F.mul (F.sq alpha) m1) (F.inv alpha) = F.mul alpha m1 := by
    unfold OrderedField.sq
    calc
      F.mul (F.mul (F.mul alpha alpha) m1) (F.inv alpha)
        = F.mul (F.mul alpha m1) (F.mul alpha (F.inv alpha)) := by
          rw [F.mul_assoc alpha alpha m1, F.mul_comm alpha m1, ← F.mul_assoc alpha m1 alpha,
              F.mul_assoc (F.mul alpha m1) alpha (F.inv alpha), F.mul_comm alpha m1]
      _ = F.mul (F.mul alpha m1) F.one := by rw [F.mul_inv_cancel alpha hne]
      _ = F.mul alpha m1 := F.mul_one _
  have ht2 : F.mul (F.mul (F.mul (F.embedNat 2) alpha) cross) (F.inv alpha) =
             F.mul (F.embedNat 2) cross := by
    calc
      F.mul (F.mul (F.mul (F.embedNat 2) alpha) cross) (F.inv alpha)
        = F.mul (F.mul (F.embedNat 2) cross) (F.mul alpha (F.inv alpha)) := by
          rw [F.mul_assoc (F.embedNat 2) alpha cross, F.mul_comm alpha cross,
              ← F.mul_assoc (F.embedNat 2) cross alpha,
              F.mul_assoc (F.mul (F.embedNat 2) cross) alpha (F.inv alpha)]
      _ = F.mul (F.mul (F.embedNat 2) cross) F.one := by rw [F.mul_inv_cancel alpha hne]
      _ = F.mul (F.embedNat 2) cross := F.mul_one _
  have ht3 : F.mul m2 (F.inv alpha) = F.mul (F.inv alpha) m2 := F.mul_comm _ _
  rw [ht1, ht2, ht3] at hdiv
  -- Now 0 <= (alpha*m1 - 2*cross) + inv(alpha)*m2
  -- Show RHS - LHS = (alpha*m1 - 2*cross) + inv(alpha)*m2
  apply F.le_of_sub_nonneg
  have heq : F.sub (F.add (F.mul (F.add F.one alpha) m1)
                          (F.mul (F.add F.one (F.inv alpha)) m2))
                   (F.add (F.add m1 (F.mul (F.embedNat 2) cross)) m2) =
             F.add (F.sub (F.mul alpha m1) (F.mul (F.embedNat 2) cross))
                   (F.mul (F.inv alpha) m2) := by
    rw [F.right_distrib, F.right_distrib, F.one_mul, F.one_mul]
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add, F.neg_add]
    let x1 := m1
    let x2 := F.mul alpha m1
    let y1 := m2
    let y2 := F.mul (F.inv alpha) m2
    let nc := F.neg (F.mul (F.embedNat 2) cross)
    let nx1 := F.neg m1
    let ny1 := F.neg m2
    change F.add (F.add (F.add x1 x2) (F.add y1 y2)) (F.add (F.add nx1 nc) ny1) =
           F.add (F.add x2 nc) y2
    have hrearr : F.add (F.add (F.add x1 x2) (F.add y1 y2)) (F.add (F.add nx1 nc) ny1) =
                  F.add (F.add (F.add x1 nx1) (F.add y1 ny1)) (F.add (F.add x2 nc) y2) := by
      calc
        F.add (F.add (F.add x1 x2) (F.add y1 y2)) (F.add (F.add nx1 nc) ny1)
          = F.add (F.add (F.add x1 y1) (F.add x2 y2)) (F.add (F.add nx1 ny1) nc) := by
            congr 1
            · rw [F.add_assoc x1 x2, ← F.add_assoc x2 y1 y2, F.add_comm x2 y1,
                  F.add_assoc y1 x2 y2, ← F.add_assoc x1 y1]
            · rw [F.add_assoc nx1 nc ny1, F.add_comm nc ny1, ← F.add_assoc nx1 ny1 nc]
        _ = F.add (F.add (F.add x1 y1) (F.add nx1 ny1)) (F.add (F.add x2 y2) nc) := by
            rw [F.add_assoc (F.add x1 y1), ← F.add_assoc (F.add x2 y2),
                F.add_comm (F.add x2 y2) (F.add nx1 ny1),
                F.add_assoc (F.add nx1 ny1), ← F.add_assoc (F.add x1 y1)]
        _ = F.add (F.add (F.add x1 nx1) (F.add y1 ny1)) (F.add (F.add x2 nc) y2) := by
            congr 1
            · rw [F.add_assoc x1 y1, ← F.add_assoc y1 nx1 ny1, F.add_comm y1 nx1,
                  F.add_assoc nx1 y1 ny1, ← F.add_assoc x1 nx1]
            · rw [F.add_assoc x2 y2 nc, F.add_comm y2 nc, ← F.add_assoc x2 nc y2]
    rw [hrearr, F.add_neg_cancel, F.add_neg_cancel, F.zero_add, F.zero_add]
  rw [heq]
  exact hdiv

/--
**CR Projection Index Transfer Lemma (Abstract Form):**
On a subspace where:
- `A_u = A1 + A2` (broken-energy orthogonality / Pythagoras),
- `s * m1 <= A1` (discrete inertia `A_h - s*M_h >= 0` on codimension-`k` subspace),
- `m2 <= eps * A2` (elementwise Kuhn CR bound),
- `M_u <= (1 + s*eps) * m1 + (1 + (s*eps)^{-1}) * m2` (Young inequality with `alpha = s*eps`),
we obtain `M_u <= (1/s + eps) * A_u`, hence if `1/s + eps < 1` and `A_u >= 0` (resp. `A_u > 0`),
then `A_u - M_u >= 0` (resp. `A_u - M_u > 0`), certifying continuous Morse index `<= k`.
-/
theorem cr_projection_index_transfer {s eps A1 A2 m1 m2 M_u : R}
    (hs : F.lt F.zero s) (heps : F.lt F.zero eps)
    (hdisc : F.le (F.mul s m1) A1)
    (herr : F.le m2 (F.mul eps A2))
    (hyoung : F.le M_u
      (F.add (F.mul (F.add F.one (F.mul s eps)) m1)
             (F.mul (F.add F.one (F.inv (F.mul s eps))) m2))) :
    F.le M_u (F.mul (F.add (F.inv s) eps) (F.add A1 A2)) := by
  have hs_ne : s ≠ F.zero := F.ne_zero_of_pos hs
  have heps_ne : eps ≠ F.zero := F.ne_zero_of_pos heps
  have hgate_pos : F.lt F.zero (F.add (F.inv s) eps) := by
    have h := F.add_lt_add_of_lt_of_le (F.inv_pos hs) (F.le_of_lt heps)
    rw [F.zero_add] at h
    exact h
  have hgate_nn : F.le F.zero (F.add (F.inv s) eps) := F.le_of_lt hgate_pos
  -- Identity 1: (1 + s*eps) * m1 = (1/s + eps) * (s * m1)
  have hid1 : F.mul (F.add F.one (F.mul s eps)) m1 =
              F.mul (F.add (F.inv s) eps) (F.mul s m1) := by
    rw [← F.mul_assoc (F.add (F.inv s) eps) s m1, F.right_distrib (F.inv s) eps s,
        F.inv_mul_cancel hs_ne, F.mul_comm eps s]
  -- Identity 2: (1 + (s*eps)^{-1}) * m2 = (1/s + eps) * (eps^{-1} * m2)
  have hid2 : F.mul (F.add F.one (F.inv (F.mul s eps))) m2 =
              F.mul (F.add (F.inv s) eps) (F.mul (F.inv eps) m2) := by
    rw [← F.mul_assoc (F.add (F.inv s) eps) (F.inv eps) m2,
        F.right_distrib (F.inv s) eps (F.inv eps),
        F.mul_inv_cancel eps heps_ne, F.inv_mul hs_ne heps_ne, F.add_comm]
  have hm2_le : F.le (F.mul (F.inv eps) m2) A2 := by
    have h := F.mul_le_mul_of_nonneg_left herr (F.le_of_lt (F.inv_pos heps))
    rw [← F.mul_assoc, F.inv_mul_cancel heps_ne, F.one_mul] at h
    exact h
  have hbound1 := F.mul_le_mul_of_nonneg_left hdisc hgate_nn
  have hbound2 := F.mul_le_mul_of_nonneg_left hm2_le hgate_nn
  have hsum := F.add_le_add hbound1 hbound2
  rw [← F.left_distrib (F.add (F.inv s) eps) A1 A2] at hsum
  rw [hid1, hid2] at hyoung
  exact F.le_trans hyoung hsum

/-- Strict positivity corollary when `1/s + eps < 1` and `A_u > 0`. -/
theorem cr_projection_strict_coercivity {s eps A_u M_u : R}
    (hgate : F.lt (F.add (F.inv s) eps) F.one)
    (hAu_pos : F.lt F.zero A_u)
    (hMu : F.le M_u (F.mul (F.add (F.inv s) eps) A_u)) :
    F.lt F.zero (F.sub A_u M_u) := by
  have h1 := F.mul_lt_mul_of_pos_right hgate hAu_pos
  rw [F.one_mul] at h1
  exact F.sub_pos_of_lt (F.lt_of_le_of_lt hMu h1)

end CRIndexTransfer

/-!
## Dual-Geometry Kernel-Checked Exact Rational Certificates (Zero Floats!)
-/

/-- Self-certified rational upper bound on `lambda_*`: `91700526 / 10^7 = 9.1700526`. -/
def lam_star_hi_cert : Q := Q.mk' 91700526 10000000

/-- Rational lower and upper bounds on `gamma = sqrt(pi^2 - lam_star_hi_cert)`. -/
def gamma_lo_cert : Q := Q.mk' 8363921 10000000
def gamma_hi_cert : Q := Q.mk' 8363922 10000000

/-- Rational lower and upper bounds on `C_wirt = lam_star_hi_cert - pi^2 / 2`. -/
def Cw_lo_cert : Q := Q.mk' 42352503 10000000
def Cw_hi_cert : Q := Q.mk' 5294063 1250000

theorem gamma_lo_pos : Q.lt Q.zero gamma_lo_cert := by decide
theorem gamma_lo_sq_le_gap :
    Q.le (Q.sq gamma_lo_cert) (Q.sub (Q.sq pi_lo) lam_star_hi_cert) := by decide
theorem gap_le_gamma_hi_sq :
    Q.le (Q.sub (Q.sq pi_hi) lam_star_hi_cert) (Q.sq gamma_hi_cert) := by decide

theorem Cw_lo_pos : Q.lt Q.zero Cw_lo_cert := by decide
theorem Cw_lo_le_true :
    Q.le Cw_lo_cert (Q.sub lam_star_hi_cert (Q.mul (Q.mk' 1 2) (Q.sq pi_hi))) := by decide
theorem Cw_true_le_hi :
    Q.le (Q.sub lam_star_hi_cert (Q.mul (Q.mk' 1 2) (Q.sq pi_lo))) Cw_hi_cert := by decide

/-- Enclosure of `gamma = sqrt(pi^2 - lam_hi)` in any ordered field. -/
theorem gamma_enclosure {R : Type} (F : OrderedField R) {pi gamma : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nonneg : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_hi_cert)) :
    F.le (F.embedQ gamma_lo_cert) gamma ∧ F.le gamma (F.embedQ gamma_hi_cert) := by
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hglo_pos : F.lt F.zero (F.embedQ gamma_lo_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono gamma_lo_pos
  have hghi_pos : F.lt F.zero (F.embedQ gamma_hi_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono (by decide)
  have hsq_lo : F.le (F.sq (F.embedQ gamma_lo_cert)) (F.sq gamma) := by
    rw [hgamma_sq, ← F.embedQ_sq]
    have h1 := F.embedQ_le_mono gamma_lo_sq_le_gap
    rw [F.embedQ_sub] at h1
    exact F.le_trans h1 (F.sub_le_sub hpi2.1 (F.le_refl _))
  have hsq_hi : F.le (F.sq gamma) (F.sq (F.embedQ gamma_hi_cert)) := by
    rw [hgamma_sq, ← F.embedQ_sq]
    have h1 := F.embedQ_le_mono gap_le_gamma_hi_sq
    rw [F.embedQ_sub] at h1
    exact F.le_trans (F.sub_le_sub hpi2.2 (F.le_refl _)) h1
  -- Deduce a <= b from a^2 <= b^2 when a + b > 0:
  -- b^2 - a^2 = (b - a)*(b + a) >= 0 and b + a > 0 => b - a >= 0
  have sq_diff : ∀ x y : R, F.sub (F.sq y) (F.sq x) = F.mul (F.sub y x) (F.add y x) := by
    intro x y
    unfold OrderedField.sq
    rw [F.sub_mul, F.left_distrib, F.left_distrib, F.mul_comm x y]
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add]
    let a := F.mul y y
    let b := F.mul y x
    let c := F.neg (F.mul x x)
    change F.add a c = F.add (F.add a b) (F.add (F.neg b) c)
    rw [F.add_assoc a b, ← F.add_assoc b (F.neg b) c, F.add_neg_cancel, F.zero_add]
  constructor
  · have hsum_pos : F.lt F.zero (F.add gamma (F.embedQ gamma_lo_cert)) := by
      have h := F.add_lt_add_of_le_of_lt hgamma_nonneg hglo_pos
      rw [F.zero_add] at h; exact h
    have hd := F.sub_nonneg_of_le hsq_lo
    rw [sq_diff] at hd
    have hsub : F.le F.zero (F.sub gamma (F.embedQ gamma_lo_cert)) := by
      apply F.le_of_mul_le_mul_of_pos_right hsum_pos
      rw [F.zero_mul]; exact hd
    exact F.le_of_sub_nonneg hsub
  · have hsum_pos : F.lt F.zero (F.add (F.embedQ gamma_hi_cert) gamma) := by
      have h := F.add_lt_add_of_lt_of_le hghi_pos hgamma_nonneg
      rw [F.zero_add] at h; exact h
    have hd := F.sub_nonneg_of_le hsq_hi
    rw [sq_diff] at hd
    have hsub : F.le F.zero (F.sub (F.embedQ gamma_hi_cert) gamma) := by
      apply F.le_of_mul_le_mul_of_pos_right hsum_pos
      rw [F.zero_mul]; exact hd
    exact F.le_of_sub_nonneg hsub

/-- Complete exact rational certificate bundle for a 3D truncation geometry `(R, delta=1/2, n=12, s=q/p)`. -/
structure Geom3DCert where
  R_val : Q
  theta : Q
  mu : Q
  p_shift : Nat
  q_shift : Nat
  q_shift_pos : 0 < q_shift
  -- 8th-power upper squaring chain for e0 = exp(-2*gamma*R) <= e0_hi
  u1 : Q
  u2 : Q
  u4 : Q
  e0_hi : Q
  -- 8th-power lower squaring chain for e0_lo <= e0 = exp(-2*gamma*R)
  l1 : Q
  l2 : Q
  l4 : Q
  e0_lo : Q
  -- Rounded intermediate bounds on c_R and d_R
  cR_hi : Q
  dR_lo : Q
  -- Explicit rational Riccati supersolution coefficients (a1, a2)
  a1 : Q
  a2 : Q
  -- Strip Riccati bounds (tm_lo <= sqrt(theta*mu), beta_lo <= sqrt(mu/theta))
  tm_lo : Q
  beta_lo : Q
  -- 8th-power upper squaring chain for E_strip = exp(-2*delta*beta) = exp(-beta) <= E_hi
  eu1 : Q
  eu2 : Q
  eu4 : Q
  E_hi : Q
  -- Positivity & squaring proofs checked by `decide`
  theta_pos : Q.lt Q.zero theta
  theta_lt_one : Q.lt theta Q.one
  mu_pos : Q.lt Q.zero mu
  a1_nonneg : Q.le Q.zero a1
  a2_nonneg : Q.le Q.zero a2
  e0_lo_pos : Q.lt Q.zero e0_lo
  -- Upper chain checks for e0
  hu1 : Q.le (expNegTaylor6 (Q.mul (Q.mk' 1 4) (Q.mul gamma_lo_cert R_val))) u1
  hu2 : Q.le (Q.sq u1) u2
  hu4 : Q.le (Q.sq u2) u4
  hu8 : Q.le (Q.sq u4) e0_hi
  -- Lower chain checks for e0
  hl1_nn : Q.le Q.zero l1
  hl2_nn : Q.le Q.zero l2
  hl4_nn : Q.le Q.zero l4
  hl1 : Q.le l1 (expNegTaylor5 (Q.mul (Q.mk' 1 4) (Q.mul gamma_hi_cert R_val)))
  hl2 : Q.le l2 (Q.sq l1)
  hl4 : Q.le l4 (Q.sq l2)
  hl8 : Q.le e0_lo (Q.sq l4)
  -- c_R and d_R rational bounds
  hcR : Q.le (Q.mul (Q.ofInt 2) (Q.mul Cw_hi_cert e0_hi)) cR_hi
  hdR_den_pos : (0 : Int) < (Q.add Q.one e0_lo).num
  hdR : Q.le dR_lo (Q.divPos (Q.mul (Q.ofInt 2) (Q.mul Cw_lo_cert (Q.sq e0_lo)))
                             (Q.add Q.one e0_lo) hdR_den_pos)
  -- 1. Tail Riccati strict inequalities
  hric1 : Q.lt cR_hi (Q.mul (Q.ofInt 2) (Q.mul gamma_lo_cert a1))
  hric2 : Q.lt (Q.sq (Q.add a1 a2)) (Q.add (Q.mul (Q.ofInt 4) (Q.mul gamma_lo_cert a2)) dR_lo)
  -- 2. Strip Riccati strict inequality
  htm_pos : Q.lt Q.zero tm_lo
  htm_sq : Q.le (Q.sq tm_lo) (Q.mul theta mu)
  hbeta_nn : Q.le Q.zero beta_lo
  hbeta_sq : Q.le (Q.mul (Q.sq beta_lo) theta) mu
  heu1 : Q.le (expNegTaylor6 (Q.mul (Q.mk' 1 8) beta_lo)) eu1
  heu2 : Q.le (Q.sq eu1) eu2
  heu4 : Q.le (Q.sq eu2) eu4
  heu8 : Q.le (Q.sq eu4) E_hi
  hE_lt_one : Q.lt E_hi Q.one
  hE_den_pos : (0 : Int) < (Q.add Q.one E_hi).num
  hstrip : Q.lt (Q.add a1 a2)
                (Q.mul tm_lo (Q.divPos (Q.sub Q.one E_hi) (Q.add Q.one E_hi) hE_den_pos))
  -- 3. Weighted 3D Kuhn CR projection gate (`n = 12`, `1/144`)
  hpi_lo_sq_pos : (0 : Int) < (Q.sq pi_lo).num
  h1mtheta_pos : (0 : Int) < (Q.sub Q.one theta).num
  hgate3d : Q.lt
    (Q.add (Q.mk' (Int.ofNat p_shift) q_shift q_shift_pos)
      (Q.mul (Q.mul (Q.add (Q.divPos (Q.ofInt 3) (Q.sq pi_lo) hpi_lo_sq_pos) (Q.mk' 1 72))
                    (Q.mk' 1 144))
             (Q.divPos (Q.add lam_star_hi_cert mu) (Q.sub Q.one theta) h1mtheta_pos)))
    Q.one

/-- Primary geometry certificate: `(R = 2.0, delta = 0.5, n = 12, s = 103/100)`. -/
def geom_R20 : Geom3DCert where
  R_val := Q.ofInt 2
  theta := Q.mk' 508000 10000000
  mu := Q.mk' 7413000 10000000
  p_shift := 100
  q_shift := 103
  q_shift_pos := by decide
  u1 := Q.mk' 102849 156250
  u2 := Q.mk' 866543 2000000
  u4 := Q.mk' 938621 5000000
  e0_hi := Q.mk' 88101 2500000
  l1 := Q.mk' 6582261 10000000
  l2 := Q.mk' 866523 2000000
  l4 := Q.mk' 375431 2000000
  e0_lo := Q.mk' 352371 10000000
  cR_hi := Q.mk' 2985039 10000000
  dR_lo := Q.mk' 50797 5000000
  a1 := Q.mk' 71379 400000
  a2 := Q.mk' 72733 10000000
  tm_lo := Q.mk' 1940567 10000000
  beta_lo := Q.mk' 9550039 2500000
  eu1 := Q.mk' 3101661 5000000
  eu2 := Q.mk' 3848121 10000000
  eu4 := Q.mk' 370201 2500000
  E_hi := Q.mk' 219279 10000000
  theta_pos := by decide
  theta_lt_one := by decide
  mu_pos := by decide
  a1_nonneg := by decide
  a2_nonneg := by decide
  e0_lo_pos := by decide
  hu1 := by decide
  hu2 := by decide
  hu4 := by decide
  hu8 := by decide
  hl1_nn := by decide
  hl2_nn := by decide
  hl4_nn := by decide
  hl1 := by decide
  hl2 := by decide
  hl4 := by decide
  hl8 := by decide
  hcR := by decide
  hdR_den_pos := by decide
  hdR := by decide
  hric1 := by decide
  hric2 := by decide
  htm_pos := by decide
  htm_sq := by decide
  hbeta_nn := by decide
  hbeta_sq := by decide
  heu1 := by decide
  heu2 := by decide
  heu4 := by decide
  heu8 := by decide
  hE_lt_one := by decide
  hE_den_pos := by decide
  hstrip := by decide
  hpi_lo_sq_pos := by decide
  h1mtheta_pos := by decide
  hgate3d := by decide

/-- Secondary geometry certificate: `(R = 2.5, delta = 0.5, n = 12, s = 41/40)`. -/
def geom_R25 : Geom3DCert where
  R_val := Q.mk' 5 2
  theta := Q.mk' 221000 10000000
  mu := Q.mk' 3082000 10000000
  p_shift := 40
  q_shift := 41
  q_shift_pos := by decide
  u1 := Q.mk' 185279 312500
  u2 := Q.mk' 3515219 10000000
  u4 := Q.mk' 1235677 10000000
  e0_hi := Q.mk' 15269 1000000
  l1 := Q.mk' 5928643 10000000
  l2 := Q.mk' 5492 15625
  l4 := Q.mk' 617719 5000000
  e0_lo := Q.mk' 15263 1000000
  cR_hi := Q.mk' 1293361 10000000
  dR_lo := Q.mk' 4859 2500000
  a1 := Q.mk' 38659 500000
  a2 := Q.mk' 253 200000
  tm_lo := Q.mk' 825301 10000000
  beta_lo := Q.mk' 37343943 10000000
  eu1 := Q.mk' 6270069 10000000
  eu2 := Q.mk' 3931377 10000000
  eu4 := Q.mk' 1545573 10000000
  E_hi := Q.mk' 1493 62500
  theta_pos := by decide
  theta_lt_one := by decide
  mu_pos := by decide
  a1_nonneg := by decide
  a2_nonneg := by decide
  e0_lo_pos := by decide
  hu1 := by decide
  hu2 := by decide
  hu4 := by decide
  hu8 := by decide
  hl1_nn := by decide
  hl2_nn := by decide
  hl4_nn := by decide
  hl1 := by decide
  hl2 := by decide
  hl4 := by decide
  hl8 := by decide
  hcR := by decide
  hdR_den_pos := by decide
  hdR := by decide
  hric1 := by decide
  hric2 := by decide
  htm_pos := by decide
  htm_sq := by decide
  hbeta_nn := by decide
  hbeta_sq := by decide
  heu1 := by decide
  heu2 := by decide
  heu4 := by decide
  heu8 := by decide
  hE_lt_one := by decide
  hE_den_pos := by decide
  hstrip := by decide
  hpi_lo_sq_pos := by decide
  h1mtheta_pos := by decide
  hgate3d := by decide

/--
**Unified 3D Analytic Chain Theorem in Any Ordered Field:**
Given any `Geom3DCert` `G` and real quantities `pi, gamma, e0_eighth, tm, beta, E_eighth`
satisfying their defining algebraic equations and alternating Taylor enclosures:
1. Tail Riccati: `c_R < 2*gamma*a1` and `(a1 + a2)^2 < 4*gamma*a2 + d_R`,
2. Strip Riccati: `a1 + a2 < tm * (1 - E_strip) / (1 + E_strip)`,
3. Weighted 3D Kuhn CR projection gate: `p/q + (3/pi^2 + 1/72)/144 * (lam_hi + mu)/(1 - theta) < 1`.
-/
theorem certify_3d_geometry {R : Type} (F : OrderedField R) (G : Geom3DCert)
    {pi gamma e0_eighth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_hi_cert))
    -- Alternating Taylor bounds on e0_eighth = exp(-gamma * R / 4)
    (he08_nn : F.le F.zero e0_eighth)
    (he08_hi : F.le e0_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 4) (Q.mul gamma_lo_cert G.R_val)))))
    (he08_lo : F.le (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 4) (Q.mul gamma_hi_cert G.R_val)))) e0_eighth)
    -- Strip sqrt(theta*mu) and Taylor upper bound on E_eighth = exp(-beta/8)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ G.theta) (F.embedQ G.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) G.beta_lo)))) :
    let C_wirt := F.sub (F.embedQ lam_star_hi_cert) (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
    let e0 := F.sq (F.sq (F.sq e0_eighth))
    let c_R := F.mul (F.embedNat 2) (F.mul C_wirt e0)
    let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    -- (1) Tail Riccati conditions
    (F.lt c_R (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ G.a1)) ∧
     F.lt (F.sq (F.add (F.embedQ G.a1) (F.embedQ G.a2)))
          (F.add (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ G.a2)) d_R)) ∧
    -- (2) Strip Riccati volume conversion condition
    F.lt (F.add (F.embedQ G.a1) (F.embedQ G.a2)) (F.mul tm tanh_val) ∧
    -- (3) Weighted 3D Kuhn CR projection gate
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 144)))
               (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ G.mu))
                      (F.sub F.one (F.embedQ G.theta)))))
      F.one := by
  intro C_wirt e0 c_R d_R E_strip tanh_val
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hgam := gamma_enclosure F hpi_lo hpi_hi hgamma_nn hgamma_sq
  have h2_nn : F.le F.zero (F.embedNat 2) := F.embedNat_nonneg 2
  have h4_nn : F.le F.zero (F.embedNat 4) := F.embedNat_nonneg 4
  have hhalf_nn : F.le F.zero (F.embedQ (Q.mk' 1 2)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  -- Bounds on C_wirt
  have hCw_lo : F.le (F.embedQ Cw_lo_cert) C_wirt := by
    have h1 := F.embedQ_le_mono Cw_lo_le_true
    rw [F.embedQ_sub, F.embedQ_mul] at h1
    exact F.le_trans h1 (F.sub_le_sub (F.le_refl _) (F.mul_le_mul_of_nonneg_left hpi2.2 hhalf_nn))
  have hCw_hi : F.le C_wirt (F.embedQ Cw_hi_cert) := by
    have h1 := F.embedQ_le_mono Cw_true_le_hi
    rw [F.embedQ_sub, F.embedQ_mul] at h1
    exact F.le_trans (F.sub_le_sub (F.le_refl _) (F.mul_le_mul_of_nonneg_left hpi2.1 hhalf_nn)) h1
  have hCw_lo_pos : F.lt F.zero (F.embedQ Cw_lo_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono Cw_lo_pos
  have hCw_nn : F.le F.zero C_wirt := F.le_trans (F.le_of_lt hCw_lo_pos) hCw_lo
  -- Bounds on e0 via 8th-power squaring chains
  have he0_hi : F.le e0 (F.embedQ G.e0_hi) := by
    apply F.pow8_le_of_chain he08_nn
      (F.le_trans he08_hi (F.embedQ_le_mono G.hu1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu8
  have he0_lo : F.le (F.embedQ G.e0_lo) e0 := by
    apply F.le_pow8_of_chain (by rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl1_nn)
      (F.le_trans (F.embedQ_le_mono G.hl1) he08_lo)
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl8
    · rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl2_nn
    · rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl4_nn
  have he0_lo_pos : F.lt F.zero (F.embedQ G.e0_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono G.e0_lo_pos
  have he0_nn : F.le F.zero e0 := F.le_trans (F.le_of_lt he0_lo_pos) he0_lo
  -- Bounds on c_R <= cR_hi
  have hcR_le : F.le c_R (F.embedQ G.cR_hi) := by
    have hprod : F.le (F.mul C_wirt e0) (F.mul (F.embedQ Cw_hi_cert) (F.embedQ G.e0_hi)) :=
      F.mul_le_mul hCw_hi he0_hi he0_nn (F.le_trans hCw_nn hCw_hi)
    have h1 := F.mul_le_mul_of_nonneg_left hprod h2_nn
    have h2 := F.embedQ_le_mono G.hcR
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at h2
    exact F.le_trans h1 h2
  -- Bounds on d_R >= dR_lo:
  -- Note x -> x^2 / (1 + x) is increasing for x >= 0:
  -- For 0 <= a <= b: b^2(1+a) - a^2(1+b) = (b-a)(b+a+ab) >= 0
  have hdR_ge : F.le (F.embedQ G.dR_lo) d_R := by
    have h1e0lo_pos : F.lt F.zero (F.add F.one (F.embedQ G.e0_lo)) := by
      have h := F.add_lt_add_of_lt_of_le F.zero_lt_one (F.le_of_lt he0_lo_pos)
      rw [F.zero_add] at h; exact h
    have h1e0_pos : F.lt F.zero (F.add F.one e0) :=
      F.lt_of_lt_of_le h1e0lo_pos (F.add_le_add_left he0_lo F.one)
    have hfrac_mono : F.le (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo)))
                           (F.div (F.sq e0) (F.add F.one e0)) := by
      have hprod_pos := F.mul_pos h1e0lo_pos h1e0_pos
      apply F.le_of_mul_le_mul_of_pos_right hprod_pos
      have hL : F.mul (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo)))
                      (F.mul (F.add F.one (F.embedQ G.e0_lo)) (F.add F.one e0)) =
                F.mul (F.sq (F.embedQ G.e0_lo)) (F.add F.one e0) := by
        rw [← F.mul_assoc, F.div_mul_cancel (F.ne_zero_of_pos h1e0lo_pos)]
      have hR : F.mul (F.div (F.sq e0) (F.add F.one e0))
                      (F.mul (F.add F.one (F.embedQ G.e0_lo)) (F.add F.one e0)) =
                F.mul (F.sq e0) (F.add F.one (F.embedQ G.e0_lo)) := by
        rw [F.mul_comm (F.add F.one (F.embedQ G.e0_lo)), ← F.mul_assoc,
            F.div_mul_cancel (F.ne_zero_of_pos h1e0_pos)]
      rw [hL, hR]
      -- a^2 * (1 + b) = a^2 + a*(a*b) <= b^2 + b*(a*b) = b^2 * (1 + a)
      let a := F.embedQ G.e0_lo
      let b := e0
      have ha_nn : F.le F.zero a := F.le_of_lt he0_lo_pos
      have hab : F.le a b := he0_lo
      change F.le (F.mul (F.sq a) (F.add F.one b)) (F.mul (F.sq b) (F.add F.one a))
      rw [F.left_distrib, F.left_distrib, F.mul_one, F.mul_one]
      have hterm1 : F.le (F.sq a) (F.sq b) := F.sq_le_sq_of_nonneg ha_nn hab
      have hterm2 : F.le (F.mul (F.sq a) b) (F.mul (F.sq b) a) := by
        unfold OrderedField.sq
        have h1 : F.mul (F.mul a a) b = F.mul a (F.mul a b) := F.mul_assoc a a b
        have h2 : F.mul (F.mul b b) a = F.mul b (F.mul a b) := by
          rw [F.mul_assoc b b a, F.mul_comm b a]
        rw [h1, h2]
        exact F.mul_le_mul_of_nonneg_right hab (F.mul_nonneg ha_nn he0_nn)
      exact F.add_le_add hterm1 hterm2
    have hcoeff : F.le (F.mul (F.embedNat 2) (F.embedQ Cw_lo_cert)) (F.mul (F.embedNat 2) C_wirt) :=
      F.mul_le_mul_of_nonneg_left hCw_lo h2_nn
    have hcoeff_nn : F.le F.zero (F.mul (F.embedNat 2) C_wirt) :=
      F.mul_nonneg h2_nn hCw_nn
    have hfrac_nn : F.le F.zero (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo))) :=
      F.mul_nonneg (F.sq_nonneg _) (F.le_of_lt (F.inv_pos h1e0lo_pos))
    have hprod_le := F.mul_le_mul hcoeff hfrac_mono hfrac_nn hcoeff_nn
    -- Rewrite LHS and RHS of hprod_le
    have hLHS : F.mul (F.mul (F.embedNat 2) (F.embedQ Cw_lo_cert))
                      (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo))) =
                F.embedQ (Q.divPos (Q.mul (Q.ofInt 2) (Q.mul Cw_lo_cert (Q.sq G.e0_lo)))
                                   (Q.add Q.one G.e0_lo) G.hdR_den_pos) := by
      rw [F.embedQ_divPos, F.embedQ_mul, F.embedQ_mul, F.embedQ_sq, F.embedQ_add,
          F.embedQ_one, F.embedQ_ofInt]
      unfold OrderedField.div
      change F.mul (F.mul (F.embedNat 2) (F.embedQ Cw_lo_cert))
                   (F.mul (F.sq (F.embedQ G.e0_lo)) (F.inv (F.add F.one (F.embedQ G.e0_lo)))) =
             F.mul (F.mul (F.embedNat 2) (F.mul (F.embedQ Cw_lo_cert) (F.sq (F.embedQ G.e0_lo))))
                   (F.inv (F.add F.one (F.embedQ G.e0_lo)))
      simp only [F.mul_assoc]
    have hRHS : F.mul (F.mul (F.embedNat 2) C_wirt) (F.div (F.sq e0) (F.add F.one e0)) = d_R := by
      unfold d_R c_R OrderedField.div OrderedField.sq
      simp only [F.mul_assoc]
    rw [hLHS, hRHS] at hprod_le
    exact F.le_trans (F.embedQ_le_mono G.hdR) hprod_le
  -- Now prove all 3 parts!
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- Part 1a: c_R < 2 * gamma * a1
    have h1 := F.embedQ_lt_mono G.hric1
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at h1
    have ha1_nn : F.le F.zero (F.embedQ G.a1) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a1_nonneg
    have h2 : F.le (F.mul (F.embedNat 2) (F.mul (F.embedQ gamma_lo_cert) (F.embedQ G.a1)))
                   (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ G.a1)) := by
      rw [F.mul_assoc (F.embedNat 2) gamma (F.embedQ G.a1)]
      exact F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_right hgam.1 ha1_nn) h2_nn
    exact F.lt_of_le_of_lt hcR_le (F.lt_of_lt_of_le h1 h2)
  · -- Part 1b: (a1 + a2)^2 < 4 * gamma * a2 + d_R
    have h1 := F.embedQ_lt_mono G.hric2
    rw [F.embedQ_sq, F.embedQ_add, F.embedQ_add, F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at h1
    have ha2_nn : F.le F.zero (F.embedQ G.a2) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a2_nonneg
    have h2 : F.le (F.mul (F.embedNat 4) (F.mul (F.embedQ gamma_lo_cert) (F.embedQ G.a2)))
                   (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ G.a2)) := by
      rw [F.mul_assoc (F.embedNat 4) gamma (F.embedQ G.a2)]
      exact F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_right hgam.1 ha2_nn) h4_nn
    exact F.lt_of_lt_of_le h1 (F.add_le_add h2 hdR_ge)
  · -- Part 2: Strip Riccati a1 + a2 < tm * tanh_val
    have hE_hi : F.le E_strip (F.embedQ G.E_hi) := by
      apply F.pow8_le_of_chain hE8_nn
        (F.le_trans hE8_hi (F.embedQ_le_mono G.heu1))
      · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.heu2
      · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.heu4
      · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.heu8
    have hE_nn : F.le F.zero E_strip := F.sq_nonneg _
    have htanh_ge : F.le (F.embedQ (Q.divPos (Q.sub Q.one G.E_hi) (Q.add Q.one G.E_hi) G.hE_den_pos))
                         tanh_val := by
      rw [F.embedQ_divPos, F.embedQ_sub, F.embedQ_add, F.embedQ_one]
      exact F.cayley_ge_of_le hE_nn hE_hi
    -- Prove tm_lo <= tm from tm_lo^2 <= theta*mu = tm^2 and tm_lo > 0, tm >= 0
    have htm_ge : F.le (F.embedQ G.tm_lo) tm := by
      have hsq : F.le (F.sq (F.embedQ G.tm_lo)) (F.sq tm) := by
        rw [htm_sq, ← F.embedQ_sq, ← F.embedQ_mul]
        exact F.embedQ_le_mono G.htm_sq
      have htm_lo_pos : F.lt F.zero (F.embedQ G.tm_lo) := by
        rw [← F.embedQ_zero]; exact F.embedQ_lt_mono G.htm_pos
      have hsum_pos : F.lt F.zero (F.add tm (F.embedQ G.tm_lo)) := by
        have h := F.add_lt_add_of_le_of_lt htm_nn htm_lo_pos
        rw [F.zero_add] at h; exact h
      have hsq_diff : F.sub (F.sq tm) (F.sq (F.embedQ G.tm_lo)) =
                      F.mul (F.sub tm (F.embedQ G.tm_lo)) (F.add tm (F.embedQ G.tm_lo)) := by
        unfold OrderedField.sq
        rw [F.sub_mul, F.left_distrib, F.left_distrib, F.mul_comm (F.embedQ G.tm_lo) tm]
        rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add]
        let a := F.mul tm tm
        let b := F.mul tm (F.embedQ G.tm_lo)
        let c := F.neg (F.mul (F.embedQ G.tm_lo) (F.embedQ G.tm_lo))
        change F.add a c = F.add (F.add a b) (F.add (F.neg b) c)
        rw [F.add_assoc a b, ← F.add_assoc b (F.neg b) c, F.add_neg_cancel, F.zero_add]
      have hd := F.sub_nonneg_of_le hsq
      rw [hsq_diff] at hd
      have hsub : F.le F.zero (F.sub tm (F.embedQ G.tm_lo)) := by
        apply F.le_of_mul_le_mul_of_pos_right hsum_pos
        rw [F.zero_mul]; exact hd
      exact F.le_of_sub_nonneg hsub
    have htanh_lo_nn : F.le F.zero
        (F.embedQ (Q.divPos (Q.sub Q.one G.E_hi) (Q.add Q.one G.E_hi) G.hE_den_pos)) := by
      rw [F.embedQ_divPos, F.embedQ_sub, F.embedQ_add, F.embedQ_one]
      have hnum : F.le F.zero (F.sub F.one (F.embedQ G.E_hi)) := by
        apply F.sub_nonneg_of_le
        rw [← F.embedQ_one]
        exact F.embedQ_le_mono (Q.le_of_lt G.hE_lt_one)
      have hden : F.lt F.zero (F.add F.one (F.embedQ G.E_hi)) := by
        rw [← F.embedQ_one, ← F.embedQ_add, ← F.embedQ_zero]
        exact F.embedQ_lt_mono ((Q.pos_iff _).mpr G.hE_den_pos)
      exact F.mul_nonneg hnum (F.le_of_lt (F.inv_pos hden))
    have hprod_le : F.le
        (F.mul (F.embedQ G.tm_lo)
               (F.embedQ (Q.divPos (Q.sub Q.one G.E_hi) (Q.add Q.one G.E_hi) G.hE_den_pos)))
        (F.mul tm tanh_val) :=
      F.mul_le_mul htm_ge htanh_ge htanh_lo_nn htm_nn
    have hstrip_emb := F.embedQ_lt_mono G.hstrip
    rw [F.embedQ_add, F.embedQ_mul] at hstrip_emb
    exact F.lt_of_lt_of_le hstrip_emb hprod_le
  · -- Part 3: Weighted 3D Kuhn CR projection gate
    have hpi_lo_sq_pos : F.lt F.zero (F.embedQ (Q.sq pi_lo)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr G.hpi_lo_sq_pos)
    have h3_nn : F.le F.zero (F.embedQ (Q.ofInt 3)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
    have h144_nn : F.le F.zero (F.embedQ (Q.mk' 1 144)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
    have hdiv3 : F.le (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi))
                      (F.embedQ (Q.divPos (Q.ofInt 3) (Q.sq pi_lo) G.hpi_lo_sq_pos)) := by
      rw [F.embedQ_divPos]
      exact F.div_le_div_of_nonneg_left h3_nn hpi_lo_sq_pos hpi2.1
    have hratio_nn : F.le F.zero
        (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ G.mu))
               (F.sub F.one (F.embedQ G.theta))) := by
      have hnum : F.le F.zero (F.add (F.embedQ lam_star_hi_cert) (F.embedQ G.mu)) := by
        have hlam : F.le F.zero (F.embedQ lam_star_hi_cert) := by
          rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
        have hmu : F.le F.zero (F.embedQ G.mu) := by
          rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt G.mu_pos)
        have h := F.add_le_add hlam hmu
        rw [F.zero_add] at h; exact h
      have hden : F.lt F.zero (F.sub F.one (F.embedQ G.theta)) := by
        rw [← F.embedQ_one, ← F.embedQ_sub, ← F.embedQ_zero]
        exact F.embedQ_lt_mono ((Q.pos_iff _).mpr G.h1mtheta_pos)
      exact F.mul_nonneg hnum (F.le_of_lt (F.inv_pos hden))
    have hlhs_le : F.le
        (F.add (F.embedQ (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos))
          (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                        (F.embedQ (Q.mk' 1 144)))
                 (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ G.mu))
                        (F.sub F.one (F.embedQ G.theta)))))
        (F.embedQ
          (Q.add (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos)
            (Q.mul (Q.mul (Q.add (Q.divPos (Q.ofInt 3) (Q.sq pi_lo) G.hpi_lo_sq_pos) (Q.mk' 1 72))
                          (Q.mk' 1 144))
                   (Q.divPos (Q.add lam_star_hi_cert G.mu) (Q.sub Q.one G.theta) G.h1mtheta_pos)))) := by
      rw [F.embedQ_add, F.embedQ_mul, F.embedQ_mul, F.embedQ_add,
          F.embedQ_divPos, F.embedQ_divPos, F.embedQ_add, F.embedQ_sub, F.embedQ_one]
      apply F.add_le_add_left
      apply F.mul_le_mul_of_nonneg_right _ hratio_nn
      apply F.mul_le_mul_of_nonneg_right _ h144_nn
      apply F.add_le_add_right
      rw [← F.embedQ_divPos (Q.ofInt 3) (Q.sq pi_lo) G.hpi_lo_sq_pos]
      exact hdiv3
    have hgate_emb := F.embedQ_lt_mono G.hgate3d
    rw [F.embedQ_one] at hgate_emb
    exact F.lt_of_le_of_lt hlhs_le hgate_emb

/-- Instantiated dual-geometry theorem for Primary Geometry `(R=2.0, delta=0.5, n=12, s=103/100)`. -/
theorem certify_primary_R20 {R : Type} (F : OrderedField R)
    {pi gamma e0_eighth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_hi_cert))
    (he08_nn : F.le F.zero e0_eighth)
    (he08_hi : F.le e0_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 4) (Q.mul gamma_lo_cert geom_R20.R_val)))))
    (he08_lo : F.le (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 4) (Q.mul gamma_hi_cert geom_R20.R_val)))) e0_eighth)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ geom_R20.theta) (F.embedQ geom_R20.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) geom_R20.beta_lo)))) :
    let C_wirt := F.sub (F.embedQ lam_star_hi_cert) (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
    let e0 := F.sq (F.sq (F.sq e0_eighth))
    let c_R := F.mul (F.embedNat 2) (F.mul C_wirt e0)
    let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    (F.lt c_R (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ geom_R20.a1)) ∧
     F.lt (F.sq (F.add (F.embedQ geom_R20.a1) (F.embedQ geom_R20.a2)))
          (F.add (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ geom_R20.a2)) d_R)) ∧
    F.lt (F.add (F.embedQ geom_R20.a1) (F.embedQ geom_R20.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat geom_R20.p_shift) geom_R20.q_shift geom_R20.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 144)))
               (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ geom_R20.mu))
                      (F.sub F.one (F.embedQ geom_R20.theta)))))
      F.one :=
  certify_3d_geometry F geom_R20 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he08_nn he08_hi he08_lo htm_nn htm_sq hE8_nn hE8_hi

/-- Instantiated dual-geometry theorem for Secondary Geometry `(R=2.5, delta=0.5, n=12, s=41/40)`. -/
theorem certify_secondary_R25 {R : Type} (F : OrderedField R)
    {pi gamma e0_eighth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_hi_cert))
    (he08_nn : F.le F.zero e0_eighth)
    (he08_hi : F.le e0_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 4) (Q.mul gamma_lo_cert geom_R25.R_val)))))
    (he08_lo : F.le (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 4) (Q.mul gamma_hi_cert geom_R25.R_val)))) e0_eighth)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ geom_R25.theta) (F.embedQ geom_R25.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) geom_R25.beta_lo)))) :
    let C_wirt := F.sub (F.embedQ lam_star_hi_cert) (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
    let e0 := F.sq (F.sq (F.sq e0_eighth))
    let c_R := F.mul (F.embedNat 2) (F.mul C_wirt e0)
    let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    (F.lt c_R (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ geom_R25.a1)) ∧
     F.lt (F.sq (F.add (F.embedQ geom_R25.a1) (F.embedQ geom_R25.a2)))
          (F.add (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ geom_R25.a2)) d_R)) ∧
    F.lt (F.add (F.embedQ geom_R25.a1) (F.embedQ geom_R25.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat geom_R25.p_shift) geom_R25.q_shift geom_R25.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 144)))
               (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ geom_R25.mu))
                      (F.sub F.one (F.embedQ geom_R25.theta)))))
      F.one :=
  certify_3d_geometry F geom_R25 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he08_nn he08_hi he08_lo htm_nn htm_sq hE8_nn hE8_hi

/-!
## 3D Cross Dual-Geometry Certificates (`R = 2.0` & `R = 2.5`, `n = 10`, `C_core = lam_star_cross_hi_cert`)
-/

/-- Rational lower and upper bounds on `gamma_cross = sqrt(pi^2 - lam_star_cross_hi_cert)`. -/
def gamma_cross_lo_cert : Q := Q.mk' 18329073 10000000
def gamma_cross_hi_cert : Q := Q.mk' 9164537 5000000

theorem gamma_cross_lo_pos : Q.lt Q.zero gamma_cross_lo_cert := by decide
theorem gamma_cross_lo_sq_le_gap :
    Q.le (Q.sq gamma_cross_lo_cert) (Q.sub (Q.sq pi_lo) lam_star_cross_hi_cert) := by decide
theorem gap_le_gamma_cross_hi_sq :
    Q.le (Q.sub (Q.sq pi_hi) lam_star_cross_hi_cert) (Q.sq gamma_cross_hi_cert) := by decide

/-- Enclosure of `gamma_cross = sqrt(pi^2 - lam_star_cross_hi_cert)` in any `OrderedField R`. -/
theorem gamma_cross_enclosure {R : Type} (F : OrderedField R) {pi gamma : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_cross_hi_cert)) :
    F.le (F.embedQ gamma_cross_lo_cert) gamma ∧ F.le gamma (F.embedQ gamma_cross_hi_cert) := by
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hglo_nn : F.le F.zero (F.embedQ gamma_cross_lo_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt gamma_cross_lo_pos)
  have hghi_nn : F.le F.zero (F.embedQ gamma_cross_hi_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  constructor
  · apply F.le_of_sq_le_sq_of_nonneg hglo_nn hgamma_nn
    rw [hgamma_sq, ← F.embedQ_sq]
    have h1 := F.embedQ_le_mono gamma_cross_lo_sq_le_gap
    rw [F.embedQ_sub] at h1
    exact F.le_trans h1 (F.sub_le_sub hpi2.1 (F.le_refl _))
  · apply F.le_of_sq_le_sq_of_nonneg hgamma_nn hghi_nn
    rw [hgamma_sq, ← F.embedQ_sq]
    have h1 := F.embedQ_le_mono gap_le_gamma_cross_hi_sq
    rw [F.embedQ_sub] at h1
    exact F.le_trans (F.sub_le_sub hpi2.2 (F.le_refl _)) h1

/--
Complete exact rational certificate bundle for a 3D Cross truncation geometry
`(arm = R - 1/2, delta = 1/2, n = 10, s = q/p)` with `C_core = lam_star_cross_hi_cert`
(no `pi^2/2` subtraction on the Neumann central square) and 16th-power squaring chains
for `e0 = exp(-2 * gamma_cross * arm) = (exp(-gamma_cross * arm / 8))^16`.
-/
structure CrossGeom3DCert where
  arm_val : Q
  theta : Q
  mu : Q
  p_shift : Nat
  q_shift : Nat
  q_shift_pos : 0 < q_shift
  -- 16th-power upper squaring chain for e0 = exp(-2*gamma_cross*arm) <= e0_hi
  u1 : Q
  u2 : Q
  u4 : Q
  u8 : Q
  e0_hi : Q
  -- 16th-power lower squaring chain for e0_lo <= e0
  l1 : Q
  l2 : Q
  l4 : Q
  l8 : Q
  e0_lo : Q
  -- Intermediate bounds on c_R = 2 * lam_c * e0 and d_R = c_R * e0 / (1 + e0)
  cR_hi : Q
  dR_lo : Q
  -- Pinned rational Riccati supersolution coefficients (a1, a2)
  a1 : Q
  a2 : Q
  -- Strip Riccati bounds (tm_lo <= sqrt(theta*mu), beta_lo <= sqrt(mu/theta))
  tm_lo : Q
  beta_lo : Q
  -- 8th-power upper squaring chain for E_strip = exp(-beta) <= E_hi
  eu1 : Q
  eu2 : Q
  eu4 : Q
  E_hi : Q
  -- Positivity & squaring proofs checked by `decide`
  theta_pos : Q.lt Q.zero theta
  theta_lt_one : Q.lt theta Q.one
  mu_pos : Q.lt Q.zero mu
  a1_nonneg : Q.le Q.zero a1
  a2_nonneg : Q.le Q.zero a2
  e0_lo_pos : Q.lt Q.zero e0_lo
  -- Upper chain for e0
  hu1 : Q.le (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_lo_cert arm_val))) u1
  hu2 : Q.le (Q.sq u1) u2
  hu4 : Q.le (Q.sq u2) u4
  hu8 : Q.le (Q.sq u4) u8
  hu16 : Q.le (Q.sq u8) e0_hi
  -- Lower chain for e0
  hl1_nn : Q.le Q.zero l1
  hl2_nn : Q.le Q.zero l2
  hl4_nn : Q.le Q.zero l4
  hl8_nn : Q.le Q.zero l8
  hl1 : Q.le l1 (expNegTaylor5 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_hi_cert arm_val)))
  hl2 : Q.le l2 (Q.sq l1)
  hl4 : Q.le l4 (Q.sq l2)
  hl8 : Q.le l8 (Q.sq l4)
  hl16 : Q.le e0_lo (Q.sq l8)
  -- c_R and d_R rational bounds (C_core = lam_star_cross_hi_cert)
  hcR : Q.le (Q.mul (Q.ofInt 2) (Q.mul lam_star_cross_hi_cert e0_hi)) cR_hi
  hdR_den_pos : (0 : Int) < (Q.add Q.one e0_lo).num
  hdR : Q.le dR_lo (Q.divPos (Q.mul (Q.ofInt 2) (Q.mul lam_star_cross_hi_cert (Q.sq e0_lo)))
                             (Q.add Q.one e0_lo) hdR_den_pos)
  -- 1. Tail Riccati strict inequalities
  hric1 : Q.lt cR_hi (Q.mul (Q.ofInt 2) (Q.mul gamma_cross_lo_cert a1))
  hric2 : Q.lt (Q.sq (Q.add a1 a2)) (Q.add (Q.mul (Q.ofInt 4) (Q.mul gamma_cross_lo_cert a2)) dR_lo)
  -- 2. Strip Riccati strict inequality
  htm_pos : Q.lt Q.zero tm_lo
  htm_sq : Q.le (Q.sq tm_lo) (Q.mul theta mu)
  hbeta_nn : Q.le Q.zero beta_lo
  hbeta_sq : Q.le (Q.mul (Q.sq beta_lo) theta) mu
  heu1 : Q.le (expNegTaylor6 (Q.mul (Q.mk' 1 8) beta_lo)) eu1
  heu2 : Q.le (Q.sq eu1) eu2
  heu4 : Q.le (Q.sq eu2) eu4
  heu8 : Q.le (Q.sq eu4) E_hi
  hE_lt_one : Q.lt E_hi Q.one
  hE_den_pos : (0 : Int) < (Q.add Q.one E_hi).num
  hstrip : Q.lt (Q.add a1 a2)
                (Q.mul tm_lo (Q.divPos (Q.sub Q.one E_hi) (Q.add Q.one E_hi) hE_den_pos))
  -- 3. Weighted 3D Kuhn CR projection gate (`n = 10`, `1/100`)
  hpi_lo_sq_pos : (0 : Int) < (Q.sq pi_lo).num
  h1mtheta_pos : (0 : Int) < (Q.sub Q.one theta).num
  hgate3d : Q.lt
    (Q.add (Q.mk' (Int.ofNat p_shift) q_shift q_shift_pos)
      (Q.mul (Q.mul (Q.add (Q.divPos (Q.ofInt 3) (Q.sq pi_lo) hpi_lo_sq_pos) (Q.mk' 1 72))
                    (Q.mk' 1 100))
             (Q.divPos (Q.add lam_star_cross_hi_cert mu) (Q.sub Q.one theta) h1mtheta_pos)))
    Q.one

/-- Primary 3D Cross geometry certificate: `(R = 2.0, arm = 3/2, delta = 0.5, n = 10, s = 103/100)`. -/
def cross_geom_R20 : CrossGeom3DCert where
  arm_val := Q.mk' 3 2
  theta := Q.mk' 50000 10000000
  mu := Q.mk' 520000 10000000
  p_shift := 100
  q_shift := 103
  q_shift_pos := by decide
  u1 := Q.mk' 709163 1000000
  u2 := Q.mk' 2514561 5000000
  u4 := Q.mk' 2529207 10000000
  u8 := Q.mk' 639689 10000000
  e0_hi := Q.mk' 409203 100000000
  l1 := Q.mk' 3545803 5000000
  l2 := Q.mk' 5029087 10000000
  l4 := Q.mk' 2529171 10000000
  l8 := Q.mk' 63967 1000000
  e0_lo := Q.mk' 409177 100000000
  cR_hi := Q.mk' 5327869 100000000
  dR_lo := Q.mk' 2171 10000000
  a1 := Q.mk' 145341 10000000
  a2 := Q.mk' 0 10000000
  tm_lo := Q.mk' 32249 2000000
  beta_lo := Q.mk' 3224903 1000000
  eu1 := Q.mk' 668237 1000000
  eu2 := Q.mk' 4465407 10000000
  eu4 := Q.mk' 996993 5000000
  E_hi := Q.mk' 397599 10000000
  theta_pos := by decide
  theta_lt_one := by decide
  mu_pos := by decide
  a1_nonneg := by decide
  a2_nonneg := by decide
  e0_lo_pos := by decide
  hu1 := by decide
  hu2 := by decide
  hu4 := by decide
  hu8 := by decide
  hu16 := by decide
  hl1_nn := by decide
  hl2_nn := by decide
  hl4_nn := by decide
  hl8_nn := by decide
  hl1 := by decide
  hl2 := by decide
  hl4 := by decide
  hl8 := by decide
  hl16 := by decide
  hcR := by decide
  hdR_den_pos := by decide
  hdR := by decide
  hric1 := by decide
  hric2 := by decide
  htm_pos := by decide
  htm_sq := by decide
  hbeta_nn := by decide
  hbeta_sq := by decide
  heu1 := by decide
  heu2 := by decide
  heu4 := by decide
  heu8 := by decide
  hE_lt_one := by decide
  hE_den_pos := by decide
  hstrip := by decide
  hpi_lo_sq_pos := by decide
  h1mtheta_pos := by decide
  hgate3d := by decide

/-- Secondary 3D Cross geometry certificate: `(R = 2.5, arm = 2, delta = 0.5, n = 10, s = 41/40)`. -/
def cross_geom_R25 : CrossGeom3DCert where
  arm_val := Q.ofInt 2
  theta := Q.mk' 10000 10000000
  mu := Q.mk' 80000 10000000
  p_shift := 40
  q_shift := 41
  q_shift_pos := by decide
  u1 := Q.mk' 6324049 10000000
  u2 := Q.mk' 6249 15625
  u4 := Q.mk' 1599489 10000000
  u8 := Q.mk' 255837 10000000
  e0_hi := Q.mk' 65453 100000000
  l1 := Q.mk' 6323919 10000000
  l2 := Q.mk' 799839 2000000
  l4 := Q.mk' 399839 2500000
  l8 := Q.mk' 255793 10000000
  e0_lo := Q.mk' 6543 10000000
  cR_hi := Q.mk' 426103 50000000
  dR_lo := Q.mk' 557 100000000
  a1 := Q.mk' 23249 10000000
  a2 := Q.mk' 2 10000000
  tm_lo := Q.mk' 7071 2500000
  beta_lo := Q.mk' 28284271 10000000
  eu1 := Q.mk' 7021887 10000000
  eu2 := Q.mk' 493069 1000000
  eu4 := Q.mk' 2431171 10000000
  E_hi := Q.mk' 29553 500000
  theta_pos := by decide
  theta_lt_one := by decide
  mu_pos := by decide
  a1_nonneg := by decide
  a2_nonneg := by decide
  e0_lo_pos := by decide
  hu1 := by decide
  hu2 := by decide
  hu4 := by decide
  hu8 := by decide
  hu16 := by decide
  hl1_nn := by decide
  hl2_nn := by decide
  hl4_nn := by decide
  hl8_nn := by decide
  hl1 := by decide
  hl2 := by decide
  hl4 := by decide
  hl8 := by decide
  hl16 := by decide
  hcR := by decide
  hdR_den_pos := by decide
  hdR := by decide
  hric1 := by decide
  hric2 := by decide
  htm_pos := by decide
  htm_sq := by decide
  hbeta_nn := by decide
  hbeta_sq := by decide
  heu1 := by decide
  heu2 := by decide
  heu4 := by decide
  heu8 := by decide
  hE_lt_one := by decide
  hE_den_pos := by decide
  hstrip := by decide
  hpi_lo_sq_pos := by decide
  h1mtheta_pos := by decide
  hgate3d := by decide

/--
**Unified 3D Cross Analytic Chain Theorem in Any Ordered Field:**
Certifies the tail Riccati, strip Riccati, and weighted 3D Kuhn CR projection gate (`n = 10`)
for any `CrossGeom3DCert` `G`.
-/
theorem certify_cross_3d_geometry {R : Type} (F : OrderedField R) (G : CrossGeom3DCert)
    {pi gamma e0_sixteenth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_cross_hi_cert))
    (he016_nn : F.le F.zero e0_sixteenth)
    (he016_hi : F.le e0_sixteenth
      (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_lo_cert G.arm_val)))))
    (he016_lo : F.le
      (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_hi_cert G.arm_val))))
      e0_sixteenth)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ G.theta) (F.embedQ G.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) G.beta_lo)))) :
    let e0 := F.sq (F.sq (F.sq (F.sq e0_sixteenth)))
    let c_R := F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) e0)
    let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    (F.lt c_R (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ G.a1)) ∧
     F.lt (F.sq (F.add (F.embedQ G.a1) (F.embedQ G.a2)))
          (F.add (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ G.a2)) d_R)) ∧
    F.lt (F.add (F.embedQ G.a1) (F.embedQ G.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 100)))
               (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ G.mu))
                      (F.sub F.one (F.embedQ G.theta)))))
      F.one := by
  intro e0 c_R d_R E_strip tanh_val
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hgam := gamma_cross_enclosure F hpi_lo hpi_hi hgamma_nn hgamma_sq
  have h2_nn : F.le F.zero (F.embedNat 2) := F.embedNat_nonneg 2
  have h4_nn : F.le F.zero (F.embedNat 4) := F.embedNat_nonneg 4
  have hlam_nn : F.le F.zero (F.embedQ lam_star_cross_hi_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  -- Bounds on e0 via 16th-power squaring chains
  have he0_hi : F.le e0 (F.embedQ G.e0_hi) := by
    apply F.pow16_le_of_chain he016_nn
      (F.le_trans he016_hi (F.embedQ_le_mono G.hu1))
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hu16
  have he0_lo : F.le (F.embedQ G.e0_lo) e0 := by
    apply F.le_pow16_of_chain (by rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl1_nn)
      (F.le_trans (F.embedQ_le_mono G.hl1) he016_lo)
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl2
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl4
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl8
    · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.hl16
    · rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl2_nn
    · rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl4_nn
    · rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.hl8_nn
  have he0_lo_pos : F.lt F.zero (F.embedQ G.e0_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono G.e0_lo_pos
  have he0_nn : F.le F.zero e0 := F.le_trans (F.le_of_lt he0_lo_pos) he0_lo
  -- c_R <= cR_hi
  have hcR_le : F.le c_R (F.embedQ G.cR_hi) := by
    have h1 := F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_left he0_hi hlam_nn) h2_nn
    have h2 := F.embedQ_le_mono G.hcR
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at h2
    exact F.le_trans h1 h2
  -- d_R >= dR_lo
  have hdR_ge : F.le (F.embedQ G.dR_lo) d_R := by
    have h1e0lo_pos : F.lt F.zero (F.add F.one (F.embedQ G.e0_lo)) := by
      have h := F.add_lt_add_of_lt_of_le F.zero_lt_one (F.le_of_lt he0_lo_pos)
      rw [F.zero_add] at h; exact h
    have h1e0_pos : F.lt F.zero (F.add F.one e0) :=
      F.lt_of_lt_of_le h1e0lo_pos (F.add_le_add_left he0_lo F.one)
    have hfrac_mono : F.le (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo)))
                           (F.div (F.sq e0) (F.add F.one e0)) := by
      have hprod_pos := F.mul_pos h1e0lo_pos h1e0_pos
      apply F.le_of_mul_le_mul_of_pos_right hprod_pos
      have hL : F.mul (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo)))
                      (F.mul (F.add F.one (F.embedQ G.e0_lo)) (F.add F.one e0)) =
                F.mul (F.sq (F.embedQ G.e0_lo)) (F.add F.one e0) := by
        rw [← F.mul_assoc, F.div_mul_cancel (F.ne_zero_of_pos h1e0lo_pos)]
      have hR : F.mul (F.div (F.sq e0) (F.add F.one e0))
                      (F.mul (F.add F.one (F.embedQ G.e0_lo)) (F.add F.one e0)) =
                F.mul (F.sq e0) (F.add F.one (F.embedQ G.e0_lo)) := by
        rw [F.mul_comm (F.add F.one (F.embedQ G.e0_lo)), ← F.mul_assoc,
            F.div_mul_cancel (F.ne_zero_of_pos h1e0_pos)]
      rw [hL, hR]
      let a := F.embedQ G.e0_lo
      let b := e0
      have ha_nn : F.le F.zero a := F.le_of_lt he0_lo_pos
      change F.le (F.mul (F.sq a) (F.add F.one b)) (F.mul (F.sq b) (F.add F.one a))
      rw [F.left_distrib, F.left_distrib, F.mul_one, F.mul_one]
      have hterm1 : F.le (F.sq a) (F.sq b) := F.sq_le_sq_of_nonneg ha_nn he0_lo
      have hterm2 : F.le (F.mul (F.sq a) b) (F.mul (F.sq b) a) := by
        unfold OrderedField.sq
        have h1 : F.mul (F.mul a a) b = F.mul a (F.mul a b) := F.mul_assoc a a b
        have h2 : F.mul (F.mul b b) a = F.mul b (F.mul a b) := by
          rw [F.mul_assoc b b a, F.mul_comm b a]
        rw [h1, h2]
        exact F.mul_le_mul_of_nonneg_right he0_lo (F.mul_nonneg ha_nn he0_nn)
      exact F.add_le_add hterm1 hterm2
    have hcoeff_nn : F.le F.zero (F.mul (F.embedNat 2) (F.embedQ lam_star_cross_hi_cert)) :=
      F.mul_nonneg h2_nn hlam_nn
    have hprod_le := F.mul_le_mul_of_nonneg_left hfrac_mono hcoeff_nn
    have hLHS : F.mul (F.mul (F.embedNat 2) (F.embedQ lam_star_cross_hi_cert))
                      (F.div (F.sq (F.embedQ G.e0_lo)) (F.add F.one (F.embedQ G.e0_lo))) =
                F.embedQ (Q.divPos (Q.mul (Q.ofInt 2) (Q.mul lam_star_cross_hi_cert (Q.sq G.e0_lo)))
                                   (Q.add Q.one G.e0_lo) G.hdR_den_pos) := by
      rw [F.embedQ_divPos, F.embedQ_mul, F.embedQ_mul, F.embedQ_sq, F.embedQ_add,
          F.embedQ_one, F.embedQ_ofInt]
      unfold OrderedField.div
      change F.mul (F.mul (F.embedNat 2) (F.embedQ lam_star_cross_hi_cert))
                   (F.mul (F.sq (F.embedQ G.e0_lo)) (F.inv (F.add F.one (F.embedQ G.e0_lo)))) =
             F.mul (F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) (F.sq (F.embedQ G.e0_lo))))
                   (F.inv (F.add F.one (F.embedQ G.e0_lo)))
      simp only [F.mul_assoc]
    have hRHS : F.mul (F.mul (F.embedNat 2) (F.embedQ lam_star_cross_hi_cert))
                      (F.div (F.sq e0) (F.add F.one e0)) = d_R := by
      unfold d_R c_R OrderedField.div OrderedField.sq
      simp only [F.mul_assoc]
    rw [hLHS, hRHS] at hprod_le
    exact F.le_trans (F.embedQ_le_mono G.hdR) hprod_le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- Tail Riccati 1
    have h1 := F.embedQ_lt_mono G.hric1
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at h1
    have ha1_nn : F.le F.zero (F.embedQ G.a1) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a1_nonneg
    have h2 : F.le (F.mul (F.embedNat 2) (F.mul (F.embedQ gamma_cross_lo_cert) (F.embedQ G.a1)))
                   (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ G.a1)) := by
      rw [F.mul_assoc (F.embedNat 2) gamma (F.embedQ G.a1)]
      exact F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_right hgam.1 ha1_nn) h2_nn
    exact F.lt_of_le_of_lt hcR_le (F.lt_of_lt_of_le h1 h2)
  · -- Tail Riccati 2
    have h1 := F.embedQ_lt_mono G.hric2
    rw [F.embedQ_sq, F.embedQ_add, F.embedQ_add, F.embedQ_mul, F.embedQ_mul, F.embedQ_ofInt] at h1
    have ha2_nn : F.le F.zero (F.embedQ G.a2) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a2_nonneg
    have h2 : F.le (F.mul (F.embedNat 4) (F.mul (F.embedQ gamma_cross_lo_cert) (F.embedQ G.a2)))
                   (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ G.a2)) := by
      rw [F.mul_assoc (F.embedNat 4) gamma (F.embedQ G.a2)]
      exact F.mul_le_mul_of_nonneg_left (F.mul_le_mul_of_nonneg_right hgam.1 ha2_nn) h4_nn
    exact F.lt_of_lt_of_le h1 (F.add_le_add h2 hdR_ge)
  · -- Strip Riccati
    have hE_hi : F.le E_strip (F.embedQ G.E_hi) := by
      apply F.pow8_le_of_chain hE8_nn (F.le_trans hE8_hi (F.embedQ_le_mono G.heu1))
      · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.heu2
      · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.heu4
      · rw [← F.embedQ_sq]; exact F.embedQ_le_mono G.heu8
    have hE_nn : F.le F.zero E_strip := F.sq_nonneg _
    have htanh_ge : F.le (F.embedQ (Q.divPos (Q.sub Q.one G.E_hi) (Q.add Q.one G.E_hi) G.hE_den_pos))
                         tanh_val := by
      rw [F.embedQ_divPos, F.embedQ_sub, F.embedQ_add, F.embedQ_one]
      exact F.cayley_ge_of_le hE_nn hE_hi
    have htm_ge : F.le (F.embedQ G.tm_lo) tm := by
      have htm_lo_nn : F.le F.zero (F.embedQ G.tm_lo) := by
        rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt G.htm_pos)
      apply F.le_of_sq_le_sq_of_nonneg htm_lo_nn htm_nn
      rw [htm_sq, ← F.embedQ_sq, ← F.embedQ_mul]
      exact F.embedQ_le_mono G.htm_sq
    have htanh_lo_nn : F.le F.zero
        (F.embedQ (Q.divPos (Q.sub Q.one G.E_hi) (Q.add Q.one G.E_hi) G.hE_den_pos)) := by
      rw [F.embedQ_divPos, F.embedQ_sub, F.embedQ_add, F.embedQ_one]
      have hnum : F.le F.zero (F.sub F.one (F.embedQ G.E_hi)) := by
        apply F.sub_nonneg_of_le
        rw [← F.embedQ_one]; exact F.embedQ_le_mono (Q.le_of_lt G.hE_lt_one)
      have hden : F.lt F.zero (F.add F.one (F.embedQ G.E_hi)) := by
        rw [← F.embedQ_one, ← F.embedQ_add, ← F.embedQ_zero]
        exact F.embedQ_lt_mono ((Q.pos_iff _).mpr G.hE_den_pos)
      exact F.mul_nonneg hnum (F.le_of_lt (F.inv_pos hden))
    have hprod_le := F.mul_le_mul htm_ge htanh_ge htanh_lo_nn htm_nn
    have hstrip_emb := F.embedQ_lt_mono G.hstrip
    rw [F.embedQ_add, F.embedQ_mul] at hstrip_emb
    exact F.lt_of_lt_of_le hstrip_emb hprod_le
  · -- Weighted 3D Kuhn CR projection gate (`n = 10`, `1/100`)
    have hpi_lo_sq_pos : F.lt F.zero (F.embedQ (Q.sq pi_lo)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr G.hpi_lo_sq_pos)
    have h3_nn : F.le F.zero (F.embedQ (Q.ofInt 3)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
    have h100_nn : F.le F.zero (F.embedQ (Q.mk' 1 100)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
    have hdiv3 : F.le (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi))
                      (F.embedQ (Q.divPos (Q.ofInt 3) (Q.sq pi_lo) G.hpi_lo_sq_pos)) := by
      rw [F.embedQ_divPos]
      exact F.div_le_div_of_nonneg_left h3_nn hpi_lo_sq_pos hpi2.1
    have hratio_nn : F.le F.zero
        (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ G.mu))
               (F.sub F.one (F.embedQ G.theta))) := by
      have hnum : F.le F.zero (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ G.mu)) := by
        have hmu : F.le F.zero (F.embedQ G.mu) := by
          rw [← F.embedQ_zero]; exact F.embedQ_le_mono (Q.le_of_lt G.mu_pos)
        have h := F.add_le_add hlam_nn hmu
        rw [F.zero_add] at h; exact h
      have hden : F.lt F.zero (F.sub F.one (F.embedQ G.theta)) := by
        rw [← F.embedQ_one, ← F.embedQ_sub, ← F.embedQ_zero]
        exact F.embedQ_lt_mono ((Q.pos_iff _).mpr G.h1mtheta_pos)
      exact F.mul_nonneg hnum (F.le_of_lt (F.inv_pos hden))
    have hlhs_le : F.le
        (F.add (F.embedQ (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos))
          (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                        (F.embedQ (Q.mk' 1 100)))
                 (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ G.mu))
                        (F.sub F.one (F.embedQ G.theta)))))
        (F.embedQ
          (Q.add (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos)
            (Q.mul (Q.mul (Q.add (Q.divPos (Q.ofInt 3) (Q.sq pi_lo) G.hpi_lo_sq_pos) (Q.mk' 1 72))
                          (Q.mk' 1 100))
                   (Q.divPos (Q.add lam_star_cross_hi_cert G.mu) (Q.sub Q.one G.theta) G.h1mtheta_pos)))) := by
      rw [F.embedQ_add, F.embedQ_mul, F.embedQ_mul, F.embedQ_add,
          F.embedQ_divPos, F.embedQ_divPos, F.embedQ_add, F.embedQ_sub, F.embedQ_one]
      apply F.add_le_add_left
      apply F.mul_le_mul_of_nonneg_right _ hratio_nn
      apply F.mul_le_mul_of_nonneg_right _ h100_nn
      apply F.add_le_add_right
      rw [← F.embedQ_divPos (Q.ofInt 3) (Q.sq pi_lo) G.hpi_lo_sq_pos]
      exact hdiv3
    have hgate_emb := F.embedQ_lt_mono G.hgate3d
    rw [F.embedQ_one] at hgate_emb
    exact F.lt_of_le_of_lt hlhs_le hgate_emb

/-- Instantiated Cross Primary Geometry `(R = 2.0, arm = 3/2, delta = 0.5, n = 10, s = 103/100)`. -/
theorem certify_cross_primary_R20 {R : Type} (F : OrderedField R)
    {pi gamma e0_sixteenth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_cross_hi_cert))
    (he016_nn : F.le F.zero e0_sixteenth)
    (he016_hi : F.le e0_sixteenth
      (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_lo_cert cross_geom_R20.arm_val)))))
    (he016_lo : F.le
      (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_hi_cert cross_geom_R20.arm_val))))
      e0_sixteenth)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ cross_geom_R20.theta) (F.embedQ cross_geom_R20.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) cross_geom_R20.beta_lo)))) :
    let e0 := F.sq (F.sq (F.sq (F.sq e0_sixteenth)))
    let c_R := F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) e0)
    let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    (F.lt c_R (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ cross_geom_R20.a1)) ∧
     F.lt (F.sq (F.add (F.embedQ cross_geom_R20.a1) (F.embedQ cross_geom_R20.a2)))
          (F.add (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ cross_geom_R20.a2)) d_R)) ∧
    F.lt (F.add (F.embedQ cross_geom_R20.a1) (F.embedQ cross_geom_R20.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat cross_geom_R20.p_shift) cross_geom_R20.q_shift cross_geom_R20.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 100)))
               (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ cross_geom_R20.mu))
                      (F.sub F.one (F.embedQ cross_geom_R20.theta)))))
      F.one :=
  certify_cross_3d_geometry F cross_geom_R20 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he016_nn he016_hi he016_lo htm_nn htm_sq hE8_nn hE8_hi

/-- Instantiated Cross Secondary Geometry `(R = 2.5, arm = 2, delta = 0.5, n = 10, s = 41/40)`. -/
theorem certify_cross_secondary_R25 {R : Type} (F : OrderedField R)
    {pi gamma e0_sixteenth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_cross_hi_cert))
    (he016_nn : F.le F.zero e0_sixteenth)
    (he016_hi : F.le e0_sixteenth
      (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_lo_cert cross_geom_R25.arm_val)))))
    (he016_lo : F.le
      (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 8) (Q.mul gamma_cross_hi_cert cross_geom_R25.arm_val))))
      e0_sixteenth)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ cross_geom_R25.theta) (F.embedQ cross_geom_R25.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) cross_geom_R25.beta_lo)))) :
    let e0 := F.sq (F.sq (F.sq (F.sq e0_sixteenth)))
    let c_R := F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) e0)
    let d_R := F.div (F.mul c_R e0) (F.add F.one e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    (F.lt c_R (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ cross_geom_R25.a1)) ∧
     F.lt (F.sq (F.add (F.embedQ cross_geom_R25.a1) (F.embedQ cross_geom_R25.a2)))
          (F.add (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ cross_geom_R25.a2)) d_R)) ∧
    F.lt (F.add (F.embedQ cross_geom_R25.a1) (F.embedQ cross_geom_R25.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat cross_geom_R25.p_shift) cross_geom_R25.q_shift cross_geom_R25.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 100)))
               (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ cross_geom_R25.mu))
                      (F.sub F.one (F.embedQ cross_geom_R25.theta)))))
      F.one :=
  certify_cross_3d_geometry F cross_geom_R25 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he016_nn he016_hi he016_lo htm_nn htm_sq hE8_nn hE8_hi

/-!
## Localized Layer Core Stability (`R = 2.0, n = 12, s = 103/100`, Sorting-Based Kuhn Reflection `1/pi^2 + 1/72`)
-/

/-- Exact rational upper bound on `eps_refl = (1/pi^2 + 1/72) * (1/144) * (lam_hi + mu)/(1 - theta)` on Layer `R = 2.0`. -/
def eps_refl_layer_R20_hi : Q :=
  Q.mul (Q.mul (Q.add (Q.divPos Q.one (Q.sq pi_lo) (by decide)) (Q.mk' 1 72))
               (Q.mk' 1 144))
        (Q.divPos (Q.add lam_star_hi_cert geom_R20.mu) (Q.sub Q.one geom_R20.theta) (by decide))

/-- Exact rational lower bound on `b = 1 - 100/103 - eps_refl` on Layer `R = 2.0`. -/
def b_refl_layer_R20_lo : Q :=
  Q.sub (Q.sub Q.one (Q.mk' 100 103)) eps_refl_layer_R20_hi

theorem b_refl_layer_R20_lo_pos : Q.lt Q.zero b_refl_layer_R20_lo := by decide
theorem b_refl_layer_R20_lo_lt_one : Q.lt b_refl_layer_R20_lo Q.one := by decide
theorem one_sub_b_refl_pos : (0 : Int) < (Q.sub Q.one b_refl_layer_R20_lo).num := by decide

theorem localized_core_stability_coeff_Q :
    Q.lt (Q.mk' 194521366308 1000000000000)
         (Q.mul (Q.divPos b_refl_layer_R20_lo (Q.sub Q.one b_refl_layer_R20_lo) one_sub_b_refl_pos)
                lam_star_hi_cert) := by decide

theorem coeff_cert_gt_19_100 :
    Q.lt (Q.mk' 19 100) (Q.mk' 194521366308 1000000000000) := by decide

theorem localized_core_stability_lam2_Q :
    Q.equiv (Q.mk' 9364573966308 1000000000000)
            (Q.add lam_star_hi_cert (Q.mk' 194521366308 1000000000000)) := by decide

/--
**Localized Layer Core Stability (`R = 2.0, n = 12, s = 103/100`) in Any Ordered Field:**
Using the sorting-based Kuhn simplex reflection constant `kappa_refl^2 = 1/pi^2 + 1/72`:
- `0 < b = 1 - 100/103 - eps_refl < 1`,
- `coeff = (b / (1 - b)) * (91700526 / 10^7) > 194521366308 / 10^12 > 19/100`,
- `lam2_N_lb = (91700526 / 10^7) + coeff > 9364573966308 / 10^12`.
-/
theorem localized_core_stability_layer_R20 {R : Type} (F : OrderedField R) {pi : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi)) :
    let eps_refl :=
      F.mul (F.mul (F.add (F.div F.one (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                   (F.embedQ (Q.mk' 1 144)))
            (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ geom_R20.mu))
                   (F.sub F.one (F.embedQ geom_R20.theta)))
    let b := F.sub (F.sub F.one (F.embedQ (Q.mk' 100 103))) eps_refl
    let coeff := F.mul (F.div b (F.sub F.one b)) (F.embedQ lam_star_hi_cert)
    let lam2_N_lb := F.add (F.embedQ lam_star_hi_cert) coeff
    F.lt F.zero b ∧
    F.lt (F.embedQ (Q.mk' 194521366308 1000000000000)) coeff ∧
    F.lt (F.embedQ (Q.mk' 19 100)) coeff ∧
    F.lt (F.embedQ (Q.mk' 9364573966308 1000000000000)) lam2_N_lb := by
  intro eps_refl b coeff lam2_N_lb
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hpi_lo_sq_pos : F.lt F.zero (F.embedQ (Q.sq pi_lo)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono (by decide)
  have hpi_sq_pos : F.lt F.zero (F.sq pi) := F.lt_of_lt_of_le hpi_lo_sq_pos hpi2.1
  have h144_nn : F.le F.zero (F.embedQ (Q.mk' 1 144)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hratio_nn : F.le F.zero
      (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ geom_R20.mu))
             (F.sub F.one (F.embedQ geom_R20.theta))) := by
    have hq : Q.le Q.zero (Q.divPos (Q.add lam_star_hi_cert geom_R20.mu)
                                    (Q.sub Q.one geom_R20.theta) (by decide)) := by decide
    have h := F.embedQ_le_mono hq
    rw [F.embedQ_zero, F.embedQ_divPos, F.embedQ_add, F.embedQ_sub, F.embedQ_one] at h
    exact h
  have heps_nn : F.le F.zero eps_refl := by
    have h1 : F.le F.zero (F.add (F.div F.one (F.sq pi)) (F.embedQ (Q.mk' 1 72))) := by
      have ha : F.le F.zero (F.div F.one (F.sq pi)) :=
        F.mul_nonneg (F.le_of_lt F.zero_lt_one) (F.le_of_lt (F.inv_pos hpi_sq_pos))
      have hb : F.le F.zero (F.embedQ (Q.mk' 1 72)) := by
        rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
      have h := F.add_le_add ha hb; rw [F.zero_add] at h; exact h
    exact F.mul_nonneg (F.mul_nonneg h1 h144_nn) hratio_nn
  have heps_le : F.le eps_refl (F.embedQ eps_refl_layer_R20_hi) := by
    unfold eps_refl eps_refl_layer_R20_hi
    rw [F.embedQ_mul, F.embedQ_mul, F.embedQ_add, F.embedQ_divPos, F.embedQ_one,
        F.embedQ_divPos, F.embedQ_add, F.embedQ_sub, F.embedQ_one]
    apply F.mul_le_mul_of_nonneg_right _ hratio_nn
    apply F.mul_le_mul_of_nonneg_right _ h144_nn
    apply F.add_le_add_right
    exact F.div_le_div_of_nonneg_left (F.le_of_lt F.zero_lt_one) hpi_lo_sq_pos hpi2.1
  have hb_ge : F.le (F.embedQ b_refl_layer_R20_lo) b := by
    unfold b b_refl_layer_R20_lo
    rw [F.embedQ_sub, F.embedQ_sub, F.embedQ_one]
    exact F.sub_le_sub (F.le_refl _) heps_le
  have hb_lo_pos : F.lt F.zero (F.embedQ b_refl_layer_R20_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono b_refl_layer_R20_lo_pos
  have hb_pos : F.lt F.zero b := F.lt_of_lt_of_le hb_lo_pos hb_ge
  -- Show b < 1 so 0 < 1 - b <= 1 - b_lo
  have hb_lt_one : F.lt b F.one := by
    unfold b
    have h100_pos : F.lt F.zero (F.embedQ (Q.mk' 100 103)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono (by decide)
    have hsum_pos : F.lt F.zero (F.add (F.embedQ (Q.mk' 100 103)) eps_refl) := by
      have h := F.add_lt_add_of_lt_of_le h100_pos heps_nn
      rw [F.zero_add] at h; exact h
    apply F.lt_of_sub_pos
    have heq : F.sub F.one (F.sub (F.sub F.one (F.embedQ (Q.mk' 100 103))) eps_refl) =
               F.add (F.embedQ (Q.mk' 100 103)) eps_refl := by
      rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg,
          F.neg_add, F.neg_add, F.neg_neg, F.neg_neg]
      rw [← F.add_assoc, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    rw [heq]; exact hsum_pos
  have h1mb_pos : F.lt F.zero (F.sub F.one b) := F.sub_pos_of_lt hb_lt_one
  have h1mb_le : F.le (F.sub F.one b) (F.sub F.one (F.embedQ b_refl_layer_R20_lo)) :=
    F.sub_le_sub (F.le_refl F.one) hb_ge
  -- Monotonicity of x -> x / (1 - x): b_lo/(1 - b_lo) <= b/(1 - b_lo) <= b/(1 - b)
  have h1mblo_pos : F.lt F.zero (F.sub F.one (F.embedQ b_refl_layer_R20_lo)) :=
    F.lt_of_lt_of_le h1mb_pos h1mb_le
  have hfrac_ge : F.le (F.div (F.embedQ b_refl_layer_R20_lo)
                              (F.sub F.one (F.embedQ b_refl_layer_R20_lo)))
                       (F.div b (F.sub F.one b)) :=
    F.le_trans (F.div_le_div_of_pos_right hb_ge h1mblo_pos)
               (F.div_le_div_of_nonneg_left (F.le_of_lt hb_pos) h1mb_pos h1mb_le)
  have hlam_nn : F.le F.zero (F.embedQ lam_star_hi_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have hcoeff_gt : F.lt (F.embedQ (Q.mk' 194521366308 1000000000000)) coeff := by
    have hq := F.embedQ_lt_mono localized_core_stability_coeff_Q
    rw [F.embedQ_mul, F.embedQ_divPos, F.embedQ_sub, F.embedQ_one] at hq
    exact F.lt_of_lt_of_le hq (F.mul_le_mul_of_nonneg_right hfrac_ge hlam_nn)
  have hcoeff_gt_19 : F.lt (F.embedQ (Q.mk' 19 100)) coeff :=
    F.lt_trans (F.embedQ_lt_mono coeff_cert_gt_19_100) hcoeff_gt
  have hlam2_gt : F.lt (F.embedQ (Q.mk' 9364573966308 1000000000000)) lam2_N_lb := by
    rw [F.embedQ_equiv localized_core_stability_lam2_Q, F.embedQ_add]
    exact F.add_lt_add_left hcoeff_gt (F.embedQ lam_star_hi_cert)
  exact ⟨hb_pos, hcoeff_gt, hcoeff_gt_19, hlam2_gt⟩

end Fichera
