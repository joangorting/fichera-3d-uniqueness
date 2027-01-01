import Init
import Fichera.Rat
import Fichera.TraceKernel
import Fichera.OneTrace
import Fichera.TwoDBridge
import Fichera.TailRiccati
import Fichera.SymmetryS3

/-!
# Top-Level Unified Conditional Proof Bridge (3D Dirichlet Fichera Layer & Cross)

Honest conditional scope:
- This library formally verifies the exact rational arithmetic, algebraic identities,
  constructive linear-functional negative-2-plane obstruction, Riccati & strip-conversion
  inequalities, 1-trace scalar inequalities, localized core stability, `S_3` and `C_2^3 ⋊ S_3`
  symmetry reductions, and Goerisch-Temple spectral algebra in any `OrderedField R`.
- PDE Sobolev/Laplacian operators, min-max theory, and binary witness evaluations are NOT
  formalized inside Lean; every PDE/variational/numerical input is declared explicitly as
  a named hypothesis.

Exported top-level theorems (all audited to depend ONLY on `{propext}` or no axioms):
1. `fichera_analytic_one_trace_uniqueness_bridge`
2. `fichera_layer_2d_uniqueness_and_enclosure`
3. `fichera_layer_theorem_A_primary`
4. `fichera_layer_theorem_A_secondary`
5. `fichera_layer_theorem_B_enclosure`
6. `fichera_cross_2d_uniqueness_and_enclosure`
7. `fichera_cross_theorem_A_primary`
8. `fichera_cross_theorem_A_secondary`
9. `fichera_cross_theorem_B_enclosure`
10. `fichera_unified_binding_gap_ratio`
-/

namespace Fichera

/-!
## Canonical Rational Claim Properties (`claims.tsv`)
-/

theorem lbend_lo_pos : Q.lt Q.zero lbend_lo := by decide
theorem lbend_lo_lt_hi : Q.lt lbend_lo lbend_hi := by decide
theorem lbend_width_exact : Q.equiv (Q.sub lbend_hi lbend_lo) (Q.mk' 203 10000000) := by decide
theorem lbend_encloses_benchmark :
    Q.lt lbend_lo bench_2d_lo ∧ Q.lt bench_2d_hi lbend_hi := by decide
theorem lbend_hi_lt_lam_star_hi_cert : Q.lt lbend_hi lam_star_hi_cert := by decide
theorem lam_star_hi_cert_lt_pi_lo_sq : Q.lt lam_star_hi_cert (Q.sq pi_lo) := by decide

theorem thmb_lo_pos : Q.lt Q.zero thmb_lo := by decide
theorem thmb_lo_lt_hi : Q.lt thmb_lo thmb_hi := by decide
theorem thmb_width_exact : Q.equiv (Q.sub thmb_hi thmb_lo) (Q.mk' 264662 100000000) := by decide
theorem thmb_width_lt_3e3 : Q.lt (Q.sub thmb_hi thmb_lo) (Q.mk' 3 1000) := by decide
theorem thmb_hi_lt_lbend_lo : Q.lt thmb_hi lbend_lo := by decide
theorem binding_gap_exact :
    Q.equiv (Q.sub lbend_lo thmb_hi) (Q.mk' 25609458 100000000) := by decide
theorem binding_gap_gt_256e3 :
    Q.lt (Q.mk' 256 1000) (Q.sub lbend_lo thmb_hi) := by decide

theorem cross3d_lo_pos : Q.lt Q.zero cross3d_lo := by decide
theorem cross3d_lo_lt_hi : Q.lt cross3d_lo cross3d_hi := by decide
theorem cross3d_width_exact :
    Q.equiv (Q.sub cross3d_hi cross3d_lo) (Q.mk' 43200 100000000) := by decide
theorem cross3d_hi_lt_cross2d_lo : Q.lt cross3d_hi cross2d_lo := by decide
theorem cross_binding_gap_gt_1414e3 :
    Q.lt (Q.mk' 1414 1000) (Q.sub cross2d_lo cross3d_hi) := by decide

/-!
## 1. Purely Analytic 1-Scalar-Trace Uniqueness Bridge (Layer & Cross)
-/

/--
**Theorem 1 (`fichera_analytic_one_trace_uniqueness_bridge`):**
Invokes the four ordered-field one-trace scalar lifts (`certify_one_trace_layer` on
`row1_layer_unpert`, `row3_layer_crit`, `row4_layer_cert`, and `certify_one_trace_cross` on
`row2_cross_crit`) together with the `coth` tail, Section 7 truncation, Hardy square, and
2-plane lemmas. Its five exported conjuncts `(a)`–`(e)` expose:
- `(a)` rational planar trial inequalities `P_row1 < -0.016`, `P_row2 < -0.079`, `P_row3 < -0.002`,
  and the Row 4 comparison `lbend_hi < pi_lo^2 - (209/250)^2`;
- `(b)` the four strict trace-gain margins `A + D_0/3 > 0.043, 0.421, 0.042, 0.097` plus the
  Row 2 coordinate-odd margin `> 0.23566`;
- `(c)` the `coth` tail bound at `s = 5.4` and Section 7 truncation bounds at `T = 3` and `T = 6`;
- `(d)` pointwise excited-space weighted Hardy completion of the square;
- `(e)` no strictly negative 2-plane for `Q_form` instantiated with the certified Row 3 constants.
The per-row `C`/`L`, `k`, `k*a`, `rho < tanh(g*a)`, `H_0`, and `J < 1` inequalities are returned
directly by `certify_one_trace_layer` / `certify_one_trace_cross`, and the rational bounds
`W_0 < 1/20` and near-prism margins are proved in the certificate fields `hW0_lt_m` and
`hnear_prism` of each row bundle.
-/
theorem fichera_analytic_one_trace_uniqueness_bridge {R V : Type} (F : OrderedField R)
    {pi s2 : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hs2_nn : F.le F.zero s2) (hs2_sq : F.sq s2 = F.embedNat 2)
    -- Row 1 (Layer unperturbed, B = 50)
    {k1 e16_1 A1 D0_1 : R}
    (hk1_nn : F.le F.zero k1)
    (hk1_sq : F.sq k1 = F.add (F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
                                     (F.sq (F.embedQ row1_layer_unpert.g)))
                              (F.embedQ (Q.mk' 1 20)))
    (hA1_lb : F.le (F.div (F.mul (F.embedQ row1_layer_unpert.k_lo) (F.embedQ row1_layer_unpert.cos_ka_hi_l))
                          (F.embedQ row1_layer_unpert.sin_ka_hi_u)) A1)
    (hD0_1_lb : F.le (F.div (F.mul (F.embedQ row1_layer_unpert.k_hi) (F.embedQ row1_layer_unpert.cos_k_hi_l))
                            (F.embedQ row1_layer_unpert.sin_k_hi_l)) D0_1)
    (he1_nn : F.le F.zero e16_1)
    (he1_hi : F.le e16_1 (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul row1_layer_unpert.g row1_layer_unpert.a)))))
    -- Row 2 (Cross critical, B = 8)
    {k2 e16_2 A2 D0_2 : R}
    (hk2_nn : F.le F.zero k2)
    (hk2_sq : F.sq k2 = F.add (F.sub (F.sq (F.mul (F.embedQ (Q.mk' 1 2)) pi))
                                     (F.sq (F.embedQ row2_cross_crit.g)))
                              (F.embedQ (Q.mk' 1 20)))
    (hA2_lb : F.le (F.div (F.mul (F.embedQ row2_cross_crit.k_lo) (F.embedQ row2_cross_crit.cos_ka_hi_l))
                          (F.embedQ row2_cross_crit.sin_ka_hi_u)) A2)
    (hD0_2_lb : F.le (F.neg (F.div (F.mul (F.embedQ row2_cross_crit.k_hi) (F.embedQ row2_cross_crit.sin_k_hi_u))
                                   (F.embedQ row2_cross_crit.cos_k_hi_l))) D0_2)
    (he2_nn : F.le F.zero e16_2)
    (he2_hi : F.le e16_2 (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul row2_cross_crit.g row2_cross_crit.a)))))
    -- Row 3 (Layer critical, B = 8)
    {k3 e16_3 A3 D0_3 : R}
    (hk3_nn : F.le F.zero k3)
    (hk3_sq : F.sq k3 = F.add (F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
                                     (F.sq (F.embedQ row3_layer_crit.g)))
                              (F.embedQ (Q.mk' 1 20)))
    (hA3_lb : F.le (F.div (F.mul (F.embedQ row3_layer_crit.k_lo) (F.embedQ row3_layer_crit.cos_ka_hi_l))
                          (F.embedQ row3_layer_crit.sin_ka_hi_u)) A3)
    (hD0_3_lb : F.le (F.div (F.mul (F.embedQ row3_layer_crit.k_hi) (F.embedQ row3_layer_crit.cos_k_hi_l))
                            (F.embedQ row3_layer_crit.sin_k_hi_l)) D0_3)
    (he3_nn : F.le F.zero e16_3)
    (he3_hi : F.le e16_3 (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul row3_layer_crit.g row3_layer_crit.a)))))
    -- Row 4 (Layer comparison using certified lbend_hi, B = 8)
    {k4 e16_4 A4 D0_4 : R}
    (hk4_nn : F.le F.zero k4)
    (hk4_sq : F.sq k4 = F.add (F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
                                     (F.sq (F.embedQ row4_layer_cert.g)))
                              (F.embedQ (Q.mk' 1 20)))
    (hA4_lb : F.le (F.div (F.mul (F.embedQ row4_layer_cert.k_lo) (F.embedQ row4_layer_cert.cos_ka_hi_l))
                          (F.embedQ row4_layer_cert.sin_ka_hi_u)) A4)
    (hD0_4_lb : F.le (F.div (F.mul (F.embedQ row4_layer_cert.k_hi) (F.embedQ row4_layer_cert.cos_k_hi_l))
                            (F.embedQ row4_layer_cert.sin_k_hi_l)) D0_4)
    (he4_nn : F.le F.zero e16_4)
    (he4_hi : F.le e16_4 (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) (Q.mul row4_layer_cert.g row4_layer_cert.a)))))
    -- Section 7 & coth-tail exponentials
    {e16_coth e16_sec7_L e16_sec7_C : R}
    (hcoth_nn : F.le F.zero e16_coth)
    (hcoth_hi : F.le e16_coth (F.embedQ (expNegTaylor6 (Q.mk' 27 40))))
    (hsec7L_nn : F.le F.zero e16_sec7_L)
    (hsec7L_hi : F.le e16_sec7_L (F.embedQ (expNegTaylor6 (Q.mk' 99 320))))
    (hsec7C_nn : F.le F.zero e16_sec7_C)
    (hsec7C_hi : F.le e16_sec7_C (F.embedQ (expNegTaylor6 (Q.mk' 129 200))))
    -- Abstract 1-trace form-splitting hypotheses (instantiated with Row 3 Layer critical constants)
    (add : V → V → V) (smul : R → V → V)
    (F0 Q_form q_cube q_near q_far f0_sq v_sq : V → R) (u v : V)
    (hF0_lin : ∀ a b : R, F0 (add (smul a u) (smul b v)) =
      F.add (F.mul a (F0 u)) (F.mul b (F0 v)))
    (hsplit : ∀ w, F0 w = F.zero →
      F.le (F.add (F.add (q_cube w) (q_near w)) (q_far w)) (Q_form w))
    (hcube : ∀ w, F0 w = F.zero →
      F.le (F.mul (F.mul (F.embedQ (Q.mk' 1 3)) D0_3) (f0_sq w)) (q_cube w))
    (hnear : ∀ w, F0 w = F.zero →
      F.le (F.mul A3 (f0_sq w)) (q_near w))
    (hfar : ∀ w, F0 w = F.zero →
      let C3 := F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi)) (F.sq (F.embedQ row3_layer_crit.g))
      let b0_3 := F.div F.one (F.mul (F.embedNat 2) (F.add (F.embedNat row3_layer_crit.B) (F.embedQ row3_layer_crit.a)))
      let rho3 := F.div b0_3 (F.embedQ row3_layer_crit.g)
      let e2ga3 := F.sq (F.sq (F.sq (F.sq e16_3)))
      let H0_3 := F.div (F.mul C3 e2ga3) (F.mul (F.embedNat 2) (F.mul s2 (F.sq (F.embedQ row3_layer_crit.g))))
      let J3 := F.mul H0_3 (F.div (F.add F.one rho3) (F.pow (F.sub F.one rho3) 3))
      F.le (F.mul (F.sub F.one J3) (v_sq w)) (q_far w))
    (hf0_nn : ∀ w, F.le F.zero (f0_sq w))
    (hv_nn : ∀ w, F.le F.zero (v_sq w)) :
    -- Conclusions:
    -- (a) Row 1, Row 2, Row 3 planar trial energies strictly negative & Row 4 certified planar bound
    (Q.lt (Q.sub row1_term1_hi row1_term2_lo) (Q.mk' (-16) 1000) ∧
     Q.lt (Q.sub row2_term1_hi row2_term2_lo) (Q.mk' (-79) 1000) ∧
     Q.lt (Q.sub row3_term1_hi row3_term2_lo) (Q.mk' (-2) 1000) ∧
     Q.lt lbend_hi (Q.sub (Q.sq pi_lo) (Q.sq row4_layer_cert.g))) ∧
    -- (b) Row 1, Row 2 (incl. odd margin > 0.23566), Row 3, Row 4 strict 1-trace margins
    (F.lt (F.embedQ row1_layer_unpert.AD_target) (F.add A1 (F.mul (F.embedQ (Q.mk' 1 3)) D0_1)) ∧
     F.lt (F.embedQ row2_cross_crit.AD_target) (F.add A2 (F.mul (F.embedQ (Q.mk' 1 3)) D0_2)) ∧
     F.lt (F.embedQ row2_cross_crit.odd_target)
       (F.sub (F.sub F.one (F.div (F.add (F.sub (F.sq (F.mul (F.embedQ (Q.mk' 1 2)) pi))
                                                (F.sq (F.embedQ row2_cross_crit.g)))
                                         (F.embedQ (Q.mk' 1 (4 * row2_cross_crit.B * row2_cross_crit.B)
                                           (Nat.mul_pos (Nat.mul_pos (by decide) row2_cross_crit.B_pos) row2_cross_crit.B_pos))))
                                  (F.sq (F.mul (F.embedQ (Q.mk' 1 2)) pi))))
              (F.embedQ (Q.mk' 1 (2 * row2_cross_crit.B) (Nat.mul_pos (by decide) row2_cross_crit.B_pos)))) ∧
     F.lt (F.embedQ row3_layer_crit.AD_target) (F.add A3 (F.mul (F.embedQ (Q.mk' 1 3)) D0_3)) ∧
     F.lt (F.embedQ row4_layer_cert.AD_target) (F.add A4 (F.mul (F.embedQ (Q.mk' 1 3)) D0_4))) ∧
    -- (c) Elementary coth tail bound at s = 5.4 and Section 7 truncation coercivity at T = 3, 6
    (F.lt (F.div (F.mul (F.embedQ (Q.mk' 54 5)) (F.sq (F.sq (F.sq (F.sq e16_coth)))))
                 (F.sub F.one (F.sq (F.sq (F.sq (F.sq e16_coth))))))
          (F.embedQ (Q.mk' 1 1000)) ∧
     F.lt (F.mul (F.mul (F.embedNat 2) (F.mul (F.embedQ (Q.mk' 919 100)) (F.embedNat 16)))
                 (F.sq (F.sq (F.sq (F.sq e16_sec7_L)))))
          (F.sub (F.mul (F.embedQ (Q.mk' 1 4)) (F.sq pi)) (F.embedQ (Q.mk' 1 4))) ∧
     F.lt (F.mul (F.mul (F.embedNat 2) (F.embedQ (Q.mk' 1728 1000)))
                 (F.sq (F.sq (F.sq (F.sq e16_sec7_C)))))
          (F.embedQ (Q.mk' 1 1568))) ∧
    -- (d) Pointwise excited-space Hardy completion of the square for all W, d > 0
    (∀ {W d : R} (x z g : R), F.lt F.zero W → F.lt F.zero d →
      F.le (F.mul (F.div F.one (F.add (F.div F.one W) (F.div F.one d))) (F.sq x))
           (F.add (F.mul W (F.sq (F.add x (F.mul z g))))
                  (F.mul d (F.sq (F.mul z g))))) ∧
    -- (e) No strictly negative 2-plane for Q_form
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_form (add (smul a u) (smul b v))) F.zero) := by
  have hr1 := certify_one_trace_layer F row1_layer_unpert hpi_lo hpi_hi hs2_nn hs2_sq
    hk1_nn hk1_sq hA1_lb hD0_1_lb he1_nn he1_hi
  have hr2 := certify_one_trace_cross F row2_cross_crit hpi_lo hpi_hi hs2_nn hs2_sq
    hk2_nn hk2_sq hA2_lb hD0_2_lb he2_nn he2_hi
  have hr3 := certify_one_trace_layer F row3_layer_crit hpi_lo hpi_hi hs2_nn hs2_sq
    hk3_nn hk3_sq hA3_lb hD0_3_lb he3_nn he3_hi
  have hr4 := certify_one_trace_layer F row4_layer_cert hpi_lo hpi_hi hs2_nn hs2_sq
    hk4_nn hk4_sq hA4_lb hD0_4_lb he4_nn he4_hi
  have hcoth := coth_tail_bound_at_54_10 F hcoth_nn hcoth_hi
  have hsec7L := sec7_layer_truncation_coercivity F hpi_lo hpi_hi hsec7L_nn hsec7L_hi
  have hsec7C := sec7_cross_truncation_coercivity F hsec7C_nn hsec7C_hi
  have hAD3_pos : F.lt F.zero (F.add A3 (F.mul (F.embedQ (Q.mk' 1 3)) D0_3)) :=
    F.lt_trans hr3.2.2.2.1.1 hr3.2.2.2.1.2
  have hJ3_lt_one :
      let C3 := F.sub (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi)) (F.sq (F.embedQ row3_layer_crit.g))
      let b0_3 := F.div F.one (F.mul (F.embedNat 2) (F.add (F.embedNat row3_layer_crit.B) (F.embedQ row3_layer_crit.a)))
      let rho3 := F.div b0_3 (F.embedQ row3_layer_crit.g)
      let e2ga3 := F.sq (F.sq (F.sq (F.sq e16_3)))
      let H0_3 := F.div (F.mul C3 e2ga3) (F.mul (F.embedNat 2) (F.mul s2 (F.sq (F.embedQ row3_layer_crit.g))))
      let J3 := F.mul H0_3 (F.div (F.add F.one rho3) (F.pow (F.sub F.one rho3) 3))
      F.lt J3 F.one :=
    F.lt_trans hr3.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2
  have hno2 := one_trace_no_negative_two_plane F add smul F0 Q_form q_cube q_near q_far f0_sq v_sq
    A3 D0_3 _ u v hF0_lin hAD3_pos hJ3_lt_one hsplit hcube hnear hfar hf0_nn hv_nn
  refine ⟨⟨row1_P_lt_neg_16e3, row2_P_lt_neg_79e3, row3_P_lt_neg_2e3, row4_lbend_hi_lt_Etr⟩,
          ⟨hr1.2.2.2.1.2, hr2.2.2.2.1.2, hr2.2.2.2.2.2.2.2.2, hr3.2.2.2.1.2, hr4.2.2.2.1.2⟩,
          ⟨hcoth, hsec7L, hsec7C⟩,
          ?_, hno2⟩
  intro W d x z g hW hd
  exact weighted_hardy_completion F x z g hW hd

/-!
## 2. 3D Layer Computer-Assisted Verification Bridge (2D + Dual-Geometry 3D + Core Stability)
-/

/--
**Theorem 2 (`fichera_layer_2d_uniqueness_and_enclosure`):**
Combines 2D L-bend zero-tail reduction, symmetric/odd splitting, constructive
no-negative-2-plane obstruction, exact 2D H^1-only CR gate (`margin > 4.21e-4`),
and zero-H^2 Goerisch-Temple enclosure `lbend_lo <= lam_star <= lbend_hi < lam_star_hi_cert < pi^2`.
-/
theorem fichera_layer_2d_uniqueness_and_enclosure {R U Usym Uodd : Type} (F : OrderedField R)
    {pi lam_star lam_tilde eta0 q_rel c_F r_rel : R}
    (add : U → U → U) (smul : R → U → U) (u1 u2 : U)
    (q_full q_core q_arm1 q_arm2 : U → R)
    (q_sym : Usym → R) (q_odd : Uodd → R)
    (P_sym : U → Usym) (P_odd : U → Uodd) (ell : Usym → R)
    (hell_lin : ∀ a b : R, ell (P_sym (add (smul a u1) (smul b u2))) =
      F.add (F.mul a (ell (P_sym u1))) (F.mul b (ell (P_sym u2))))
    (hsplit : ∀ u, q_full u = F.add (q_core u) (F.add (q_arm1 u) (q_arm2 u)))
    (harm1 : ∀ u, F.le F.zero (q_arm1 u))
    (harm2 : ∀ u, F.le F.zero (q_arm2 u))
    (horth : ∀ u, q_core u = F.add (q_sym (P_sym u)) (q_odd (P_odd u)))
    (hind_sym : ∀ v, ell v = F.zero → F.le F.zero (q_sym v))
    (hind_odd : ∀ w, F.le F.zero (q_odd w))
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hlam_pos : F.lt F.zero lam_star)
    (heta0_nn : F.le F.zero eta0)
    (hfried : F.le eta0 (F.add q_rel (F.mul c_F r_rel)))
    (hspec_int : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam_star (F.sq pi)))
             (F.mul (F.mul lam_star (F.sq pi)) (F.sq eta0))))
    (hden_gt : F.lt F.one (F.mul (F.sq pi) (F.sq (F.add q_rel (F.mul c_F r_rel)))))
    (hgt_lo : F.le (F.embedQ lbend_lo)
      (F.div (F.sub (F.sq pi) lam_tilde)
             (F.sub (F.mul (F.sq pi) (F.sq (F.add q_rel (F.mul c_F r_rel)))) F.one)))
    (hrayleigh : F.le lam_star lam_tilde)
    (hgt_hi : F.le lam_tilde (F.embedQ lbend_hi)) :
    (∀ u, ell (P_sym u) = F.zero → F.le F.zero (q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (q_full (add (smul a u1) (smul b u2))) F.zero) ∧
    F.lt
      (F.add
        (F.add (F.embedQ (Q.mk' 1 10))
          (F.mul (F.add (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi)) (F.embedQ (Q.mk' 1 36)))
                 (F.embedQ (Q.mk' 1 256))))
        (F.embedQ twoD_gate_margin_cert))
      (F.div F.one (F.sq pi)) ∧
    (F.le (F.embedQ lbend_lo) lam_star ∧
     F.le lam_star (F.embedQ lbend_hi) ∧
     F.lt lam_star (F.embedQ lam_star_hi_cert) ∧
     F.lt (F.embedQ lam_star_hi_cert) (F.sq pi)) := by
  have htail := twoD_zero_tail_arm_reduction F q_full q_core q_arm1 q_arm2 hsplit harm1 harm2
  have hind := twoD_morse_index_le_one F q_full q_core q_sym q_odd P_sym P_odd ell
    htail horth hind_sym hind_odd
  have hno2 := no_negative_two_plane_of_linear_kernel_nonneg F add smul
    (fun w => ell (P_sym w)) q_full u1 u2 hell_lin hind
  have hgate := twoD_cr_projection_gate F hpi_lo hpi_hi
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hpi2_pos : F.lt F.zero (F.sq pi) := by
    have h1 : F.lt F.zero (F.embedQ (Q.sq pi_lo)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono ((Q.pos_iff _).mpr pi_lo_sq_num_pos)
    exact F.lt_of_lt_of_le h1 hpi2.1
  have hgt := goerisch_temple_with_friedrichs F hlam_pos hpi2_pos heta0_nn hfried hspec_int hden_gt
  have hlam_lo : F.le (F.embedQ lbend_lo) lam_star := F.le_trans hgt_lo hgt
  have hlam_hi : F.le lam_star (F.embedQ lbend_hi) := F.le_trans hrayleigh hgt_hi
  have hlam_lt_cert : F.lt lam_star (F.embedQ lam_star_hi_cert) :=
    F.lt_of_le_of_lt hlam_hi (F.embedQ_lt_mono lbend_hi_lt_lam_star_hi_cert)
  have hcert_lt_pi2 : F.lt (F.embedQ lam_star_hi_cert) (F.sq pi) :=
    F.lt_of_lt_of_le (F.embedQ_lt_mono lam_star_hi_cert_lt_pi_lo_sq) hpi2.1
  exact ⟨hind, hno2, hgate, hlam_lo, hlam_hi, hlam_lt_cert, hcert_lt_pi2⟩

/-- Shared 3D Layer Theorem A bridge parameterized by geometry `G`, composing `no_negative_two_plane`. -/
theorem fichera_layer_theorem_A_for_geom {R H : Type} (F : OrderedField R) (G : Geom3DCert)
    {pi gamma e0_eighth tm E_eighth : R}
    (hpi_lo : F.le (F.embedQ pi_lo) pi) (hpi_hi : F.le pi (F.embedQ pi_hi))
    (hgamma_nn : F.le F.zero gamma)
    (hgamma_sq : F.sq gamma = F.sub (F.sq pi) (F.embedQ lam_star_hi_cert))
    (he08_nn : F.le F.zero e0_eighth)
    (he08_hi : F.le e0_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 4) (Q.mul gamma_lo_cert G.R_val)))))
    (he08_lo : F.le (F.embedQ (expNegTaylor5 (Q.mul (Q.mk' 1 4) (Q.mul gamma_hi_cert G.R_val)))) e0_eighth)
    (htm_nn : F.le F.zero tm)
    (htm_sq : F.sq tm = F.mul (F.embedQ G.theta) (F.embedQ G.mu))
    (hE8_nn : F.le F.zero E_eighth)
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) G.beta_lo))))
    (add : H → H → H) (smul : R → H → H) (u1 u2 : H)
    (Q_full Q_core : H → R)
    (P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op : H → H)
    (ell : H → R)
    (hell_lin : ∀ a b : R, ell (P_triv_op (add (smul a u1) (smul b u2))) =
      F.add (F.mul a (ell (P_triv_op u1))) (F.mul b (ell (P_triv_op u2))))
    (hcore_lb : ∀ u, F.le (Q_core u) (Q_full u))
    (horth : ∀ u, Q_core u =
      F.add (F.add (Q_core (P_triv_op u)) (Q_core (P_alt_op u)))
            (F.add (Q_core (P_E2_plus_op u)) (Q_core (P_E2_minus_op u))))
    (hJ_scale : ∀ u, Q_core (J_raw_op (P_E2_plus_op u)) =
                     F.mul (F.embedNat 3) (Q_core (P_E2_plus_op u)))
    (hind_triv : ∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_core (P_triv_op u)))
    (hind_alt : ∀ u, F.le F.zero (Q_core (P_alt_op u)))
    (hind_E2_minus : ∀ u, F.le F.zero (Q_core (P_E2_minus_op u)))
    (hind_J_in_odd : ∀ u, F.le F.zero (Q_core (J_raw_op (P_E2_plus_op u)))) :
    let C_wirt := F.sub (F.embedQ lam_star_hi_cert) (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
    let e0 := F.sq (F.sq (F.sq e0_eighth))
    let c_R := F.mul (F.embedNat 2) (F.mul C_wirt e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    F.lt (F.embedQ lbend_hi) (F.embedQ lam_star_hi_cert) ∧
    (∀ e : R, F.le F.zero e → F.le e F.one →
      let y := F.add (F.mul (F.embedQ G.a1) e) (F.mul (F.embedQ G.a2) (F.sq e))
      let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ G.a1)) e)
                             (F.mul (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ G.a2)) (F.sq e)))
      F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))) F.zero) ∧
    F.lt (F.add (F.embedQ G.a1) (F.embedQ G.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 144)))
               (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ G.mu))
                      (F.sub F.one (F.embedQ G.theta)))))
      F.one ∧
    (∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_full (add (smul a u1) (smul b u2))) F.zero) := by
  intro C_wirt e0 c_R E_strip tanh_val
  have hcert := certify_3d_geometry F G hpi_lo hpi_hi hgamma_nn hgamma_sq
    he08_nn he08_hi he08_lo htm_nn htm_sq hE8_nn hE8_hi
  have hpi2 := pi_sq_enclosure F hpi_lo hpi_hi
  have hCw_nn : F.le F.zero C_wirt := by
    have hhalf_nn : F.le F.zero (F.embedQ (Q.mk' 1 2)) := by
      rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
    have h1 := F.embedQ_le_mono Cw_lo_le_true
    rw [F.embedQ_sub, F.embedQ_mul] at h1
    have hCw_lo : F.le (F.embedQ Cw_lo_cert) C_wirt :=
      F.le_trans h1 (F.sub_le_sub (F.le_refl _) (F.mul_le_mul_of_nonneg_left hpi2.2 hhalf_nn))
    have hpos : F.lt F.zero (F.embedQ Cw_lo_cert) := by
      rw [← F.embedQ_zero]; exact F.embedQ_lt_mono Cw_lo_pos
    exact F.le_trans (F.le_of_lt hpos) hCw_lo
  have he0_nn : F.le F.zero e0 := F.sq_nonneg _
  have hcR_nn : F.le F.zero c_R :=
    F.mul_nonneg (F.embedNat_nonneg 2) (F.mul_nonneg hCw_nn he0_nn)
  have ha1_nn : F.le F.zero (F.embedQ G.a1) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a1_nonneg
  have ha2_nn : F.le F.zero (F.embedQ G.a2) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a2_nonneg
  have hs3_core := s3_full_space_index_reduction F Q_core
    P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op ell
    horth hJ_scale hind_triv hind_alt hind_E2_minus hind_J_in_odd
  have hfull_ker : ∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_full u) :=
    fun u hu => F.le_trans (hs3_core u hu) (hcore_lb u)
  have hno2 := no_negative_two_plane_of_linear_kernel_nonneg F add smul
    (fun w => ell (P_triv_op w)) Q_full u1 u2 hell_lin hfull_ker
  refine ⟨F.embedQ_lt_mono lbend_hi_lt_lam_star_hi_cert, ?_, hcert.2.1, hcert.2.2, hfull_ker, hno2⟩
  intro e he0 he1
  exact riccati_halfline_complete F hcR_nn he0_nn ha1_nn ha2_nn he0 he1
    (F.le_of_lt hcert.1.1) (F.le_of_lt hcert.1.2)

/--
**Theorem 3 (`fichera_layer_theorem_A_primary`):**
Primary 3D Layer uniqueness bridge (`R = 2.0, delta = 0.5, n = 12, s = 103/100`) composed with
`no_negative_two_plane_of_linear_kernel_nonneg` AND `localized_core_stability_layer_R20`
(`coeff > 0.194521366308 > 0.19`, `lam2_N_lb > 9.364573966308`).
-/
theorem fichera_layer_theorem_A_primary {R H : Type} (F : OrderedField R)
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
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) geom_R20.beta_lo))))
    (add : H → H → H) (smul : R → H → H) (u1 u2 : H)
    (Q_full Q_core : H → R)
    (P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op : H → H)
    (ell : H → R)
    (hell_lin : ∀ a b : R, ell (P_triv_op (add (smul a u1) (smul b u2))) =
      F.add (F.mul a (ell (P_triv_op u1))) (F.mul b (ell (P_triv_op u2))))
    (hcore_lb : ∀ u, F.le (Q_core u) (Q_full u))
    (horth : ∀ u, Q_core u =
      F.add (F.add (Q_core (P_triv_op u)) (Q_core (P_alt_op u)))
            (F.add (Q_core (P_E2_plus_op u)) (Q_core (P_E2_minus_op u))))
    (hJ_scale : ∀ u, Q_core (J_raw_op (P_E2_plus_op u)) =
                     F.mul (F.embedNat 3) (Q_core (P_E2_plus_op u)))
    (hind_triv : ∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_core (P_triv_op u)))
    (hind_alt : ∀ u, F.le F.zero (Q_core (P_alt_op u)))
    (hind_E2_minus : ∀ u, F.le F.zero (Q_core (P_E2_minus_op u)))
    (hind_J_in_odd : ∀ u, F.le F.zero (Q_core (J_raw_op (P_E2_plus_op u)))) :
    let eps_refl :=
      F.mul (F.mul (F.add (F.div F.one (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                   (F.embedQ (Q.mk' 1 144)))
            (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ geom_R20.mu))
                   (F.sub F.one (F.embedQ geom_R20.theta)))
    let b := F.sub (F.sub F.one (F.embedQ (Q.mk' 100 103))) eps_refl
    let coeff := F.mul (F.div b (F.sub F.one b)) (F.embedQ lam_star_hi_cert)
    let lam2_N_lb := F.add (F.embedQ lam_star_hi_cert) coeff
    (∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_full (add (smul a u1) (smul b u2))) F.zero) ∧
    (F.lt F.zero b ∧
     F.lt (F.embedQ (Q.mk' 194521366308 1000000000000)) coeff ∧
     F.lt (F.embedQ (Q.mk' 19 100)) coeff ∧
     F.lt (F.embedQ (Q.mk' 9364573966308 1000000000000)) lam2_N_lb) := by
  have hA := fichera_layer_theorem_A_for_geom F geom_R20 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he08_nn he08_hi he08_lo htm_nn htm_sq hE8_nn hE8_hi
    add smul u1 u2 Q_full Q_core P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op ell
    hell_lin hcore_lb horth hJ_scale hind_triv hind_alt hind_E2_minus hind_J_in_odd
  have hstab := localized_core_stability_layer_R20 F hpi_lo hpi_hi
  exact ⟨hA.2.2.2.2.1, hA.2.2.2.2.2, hstab⟩

/--
**Theorem 4 (`fichera_layer_theorem_A_secondary`):**
Secondary 3D Layer uniqueness bridge (`R = 2.5, delta = 0.5, n = 12, s = 41/40`) composed with
`no_negative_two_plane_of_linear_kernel_nonneg`.
-/
theorem fichera_layer_theorem_A_secondary {R H : Type} (F : OrderedField R)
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
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) geom_R25.beta_lo))))
    (add : H → H → H) (smul : R → H → H) (u1 u2 : H)
    (Q_full Q_core : H → R)
    (P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op : H → H)
    (ell : H → R)
    (hell_lin : ∀ a b : R, ell (P_triv_op (add (smul a u1) (smul b u2))) =
      F.add (F.mul a (ell (P_triv_op u1))) (F.mul b (ell (P_triv_op u2))))
    (hcore_lb : ∀ u, F.le (Q_core u) (Q_full u))
    (horth : ∀ u, Q_core u =
      F.add (F.add (Q_core (P_triv_op u)) (Q_core (P_alt_op u)))
            (F.add (Q_core (P_E2_plus_op u)) (Q_core (P_E2_minus_op u))))
    (hJ_scale : ∀ u, Q_core (J_raw_op (P_E2_plus_op u)) =
                     F.mul (F.embedNat 3) (Q_core (P_E2_plus_op u)))
    (hind_triv : ∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_core (P_triv_op u)))
    (hind_alt : ∀ u, F.le F.zero (Q_core (P_alt_op u)))
    (hind_E2_minus : ∀ u, F.le F.zero (Q_core (P_E2_minus_op u)))
    (hind_J_in_odd : ∀ u, F.le F.zero (Q_core (J_raw_op (P_E2_plus_op u)))) :
    let C_wirt := F.sub (F.embedQ lam_star_hi_cert) (F.mul (F.embedQ (Q.mk' 1 2)) (F.sq pi))
    let e0 := F.sq (F.sq (F.sq e0_eighth))
    let c_R := F.mul (F.embedNat 2) (F.mul C_wirt e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    F.lt (F.embedQ lbend_hi) (F.embedQ lam_star_hi_cert) ∧
    (∀ e : R, F.le F.zero e → F.le e F.one →
      let y := F.add (F.mul (F.embedQ geom_R25.a1) e) (F.mul (F.embedQ geom_R25.a2) (F.sq e))
      let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ geom_R25.a1)) e)
                             (F.mul (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ geom_R25.a2)) (F.sq e)))
      F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))) F.zero) ∧
    F.lt (F.add (F.embedQ geom_R25.a1) (F.embedQ geom_R25.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat geom_R25.p_shift) geom_R25.q_shift geom_R25.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 144)))
               (F.div (F.add (F.embedQ lam_star_hi_cert) (F.embedQ geom_R25.mu))
                      (F.sub F.one (F.embedQ geom_R25.theta)))))
      F.one ∧
    (∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_full (add (smul a u1) (smul b u2))) F.zero) :=
  fichera_layer_theorem_A_for_geom F geom_R25 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he08_nn he08_hi he08_lo htm_nn htm_sq hE8_nn hE8_hi
    add smul u1 u2 Q_full Q_core P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op ell
    hell_lin hcore_lb horth hJ_scale hind_triv hind_alt hind_E2_minus hind_J_in_odd

/--
**Theorem 5 (`fichera_layer_theorem_B_enclosure`):**
Certifies the 3D Layer ground-state enclosure `lambda_1(Lambda) in [8.91129100, 8.91393762]`
via zero-H^2 Goerisch-Temple at `rho` with `lbend_lo <= rho <= lam_star`, and proves
strict binding gap `lambda_1(Lambda) + 0.256 < lambda_*`.
-/
theorem fichera_layer_theorem_B_enclosure {R : Type} (F : OrderedField R)
    {lam1 lam_star rho lam_tilde eta0 q_rel c_F r_rel : R}
    (hlam1_pos : F.lt F.zero lam1)
    (hrho_ge : F.le (F.embedQ lbend_lo) rho)
    (hrho_le : F.le rho lam_star)
    (heta0_nn : F.le F.zero eta0)
    (hfried : F.le eta0 (F.add q_rel (F.mul c_F r_rel)))
    (hspec_int : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam1 rho))
             (F.mul (F.mul lam1 rho) (F.sq eta0))))
    (hden_gt : F.lt F.one (F.mul rho (F.sq (F.add q_rel (F.mul c_F r_rel)))))
    (hgt_lo : F.le (F.embedQ thmb_lo)
      (F.div (F.sub rho lam_tilde)
             (F.sub (F.mul rho (F.sq (F.add q_rel (F.mul c_F r_rel)))) F.one)))
    (hrayleigh : F.le lam1 lam_tilde)
    (hgt_hi : F.le lam_tilde (F.embedQ thmb_hi)) :
    F.le (F.embedQ thmb_lo) lam1 ∧
    F.le lam1 (F.embedQ thmb_hi) ∧
    F.lt (F.add lam1 (F.embedQ (Q.mk' 256 1000))) lam_star ∧
    F.lt lam1 lam_star := by
  have hlb_pos : F.lt F.zero (F.embedQ lbend_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono lbend_lo_pos
  have hrho_pos : F.lt F.zero rho := F.lt_of_lt_of_le hlb_pos hrho_ge
  have hgt := goerisch_temple_with_friedrichs F hlam1_pos hrho_pos heta0_nn hfried hspec_int hden_gt
  have h1_lo : F.le (F.embedQ thmb_lo) lam1 := F.le_trans hgt_lo hgt
  have h1_hi : F.le lam1 (F.embedQ thmb_hi) := F.le_trans hrayleigh hgt_hi
  have hgap_q : Q.lt (Q.add thmb_hi (Q.mk' 256 1000)) lbend_lo := by decide
  have hgap_r : F.lt (F.add (F.embedQ thmb_hi) (F.embedQ (Q.mk' 256 1000))) (F.embedQ lbend_lo) := by
    rw [← F.embedQ_add]
    exact F.embedQ_lt_mono hgap_q
  have hgap_lam : F.lt (F.add lam1 (F.embedQ (Q.mk' 256 1000))) lam_star :=
    F.lt_of_le_of_lt (F.add_le_add_right h1_hi _)
      (F.lt_of_lt_of_le hgap_r (F.le_trans hrho_ge hrho_le))
  have h256_pos : F.lt F.zero (F.embedQ (Q.mk' 256 1000)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono (by decide)
  have hlam_lt : F.lt lam1 lam_star := by
    have hstep := F.add_lt_add_left h256_pos lam1
    rw [F.add_zero] at hstep
    exact F.lt_trans hstep hgap_lam
  exact ⟨h1_lo, h1_hi, hgap_lam, hlam_lt⟩

/-!
## 3. 3D Cross Computer-Assisted Verification Bridge (2D + Dual-Geometry 3D)
-/

/--
**Theorem 6 (`fichera_cross_2d_uniqueness_and_enclosure`):**
Combines 2D Cross `C_2^2` orthogonal splitting (`NN, DN, ND, DD`), zero-tail arm reduction,
constructive no-negative-2-plane obstruction, exact 2D H^1-only CR gate (`margin > 4.21e-4`),
and Goerisch-Temple enclosure `cross2d_lo <= lam_star_cross <= cross2d_hi < lam_star_cross_hi_cert < pi^2`.
-/
theorem fichera_cross_2d_uniqueness_and_enclosure {R U UNN UDN UND UDD : Type} (F : OrderedField R)
    {pi lam_star_cross lam_tilde eta0 q_rel c_F r_rel : R}
    (add : U → U → U) (smul : R → U → U) (u1 u2 : U)
    (q_full : U → R)
    (q_NN : UNN → R) (q_DN : UDN → R) (q_ND : UND → R) (q_DD : UDD → R)
    (P_NN : U → UNN) (P_DN : U → UDN) (P_ND : U → UND) (P_DD : U → UDD)
    (ell : UNN → R)
    (hell_lin : ∀ a b : R, ell (P_NN (add (smul a u1) (smul b u2))) =
      F.add (F.mul a (ell (P_NN u1))) (F.mul b (ell (P_NN u2))))
    (horth : ∀ w, q_full w =
      F.add (F.add (q_NN (P_NN w)) (q_DN (P_DN w)))
            (F.add (q_ND (P_ND w)) (q_DD (P_DD w))))
    (hind_NN : ∀ x, ell x = F.zero → F.le F.zero (q_NN x))
    (hind_DN : ∀ x, F.le F.zero (q_DN x))
    (hind_ND : ∀ x, F.le F.zero (q_ND x))
    (hind_DD : ∀ x, F.le F.zero (q_DD x))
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
    (∀ u, ell (P_NN u) = F.zero → F.le F.zero (q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (q_full (add (smul a u1) (smul b u2))) F.zero) ∧
    F.lt
      (F.add
        (F.add (F.embedQ (Q.mk' 1 10))
          (F.mul (F.add (F.div (F.embedQ (Q.ofInt 2)) (F.sq pi)) (F.embedQ (Q.mk' 1 36)))
                 (F.embedQ (Q.mk' 1 256))))
        (F.embedQ twoD_gate_margin_cert))
      (F.div F.one (F.sq pi)) ∧
    (F.le (F.embedQ cross2d_lo) lam_star_cross ∧
     F.le lam_star_cross (F.embedQ cross2d_hi) ∧
     F.lt lam_star_cross (F.embedQ lam_star_cross_hi_cert) ∧
     F.lt (F.embedQ lam_star_cross_hi_cert) (F.sq pi)) := by
  have hind := cross_twoD_c2_morse_index_le_one F q_full q_NN q_DN q_ND q_DD
    P_NN P_DN P_ND P_DD ell horth hind_NN hind_DN hind_ND hind_DD
  have hno2 := cross_twoD_no_negative_two_plane F add smul q_full q_NN q_DN q_ND q_DD
    P_NN P_DN P_ND P_DD ell u1 u2 hell_lin horth hind_NN hind_DN hind_ND hind_DD
  have hgate := twoD_cr_projection_gate F hpi_lo hpi_hi
  have hencl := cross_twoD_goerisch_temple_enclosure F hpi_lo hpi_hi hlam_pos heta0_nn hfried
    hspec_int hden_gt hgt_lo hrayleigh hgt_hi
  exact ⟨hind, hno2, hgate, hencl⟩

/-- Shared 3D Cross Theorem A bridge parameterized by `CrossGeom3DCert` `G`, composing `C_2^3 ⋊ S_3`. -/
theorem fichera_cross_theorem_A_for_geom {R H : Type} (F : OrderedField R) (G : CrossGeom3DCert)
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
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) G.beta_lo))))
    (add : H → H → H) (smul : R → H → H) (u1 u2 : H)
    (Q_full Q_core : H → R)
    (P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD : H → H)
    (P_triv P_alt P_E2_plus P_E2_minus J_raw_op : H → H)
    (U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN : H → H)
    (ell : H → R)
    (hell_lin : ∀ a b : R, ell (P_triv (P_NNN (add (smul a u1) (smul b u2)))) =
      F.add (F.mul a (ell (P_triv (P_NNN u1)))) (F.mul b (ell (P_triv (P_NNN u2)))))
    (hcore_lb : ∀ u, F.le (Q_core u) (Q_full u))
    (horth_c2 : ∀ w, Q_core w =
      F.add
        (F.add (F.add (Q_core (P_NNN w)) (Q_core (P_DNN w)))
               (F.add (Q_core (P_NDN w)) (Q_core (P_NND w))))
        (F.add (F.add (Q_core (P_DDN w)) (Q_core (P_DND w)))
               (F.add (Q_core (P_NDD w)) (Q_core (P_DDD w)))))
    (horth_s3 : ∀ w, Q_core w =
      F.add (F.add (Q_core (P_triv w)) (Q_core (P_alt w)))
            (F.add (Q_core (P_E2_plus w)) (Q_core (P_E2_minus w))))
    (hJ_scale : ∀ w, Q_core (J_raw_op (P_E2_plus w)) =
                     F.mul (F.embedNat 3) (Q_core (P_E2_plus w)))
    (hunit_NDN : ∀ w, Q_core (P_NDN w) = Q_core (U_NDN_to_DNN (P_NDN w)))
    (hunit_NND : ∀ w, Q_core (P_NND w) = Q_core (U_NND_to_DNN (P_NND w)))
    (hunit_DND : ∀ w, Q_core (P_DND w) = Q_core (U_DND_to_DDN (P_DND w)))
    (hunit_NDD : ∀ w, Q_core (P_NDD w) = Q_core (U_NDD_to_DDN (P_NDD w)))
    (hind_NNN_triv : ∀ w, ell (P_triv (P_NNN w)) = F.zero →
      F.le F.zero (Q_core (P_triv (P_NNN w))))
    (hind_NNN_alt : ∀ w, F.le F.zero (Q_core (P_alt (P_NNN w))))
    (hind_NNN_E2_minus : ∀ w, F.le F.zero (Q_core (P_E2_minus (P_NNN w))))
    (hind_NNN_J_in_odd : ∀ w, F.le F.zero (Q_core (J_raw_op (P_E2_plus (P_NNN w)))))
    (hind_DNN : ∀ w, F.le F.zero (Q_core (P_DNN w)))
    (hind_NDN_via_DNN : ∀ w, F.le F.zero (Q_core (U_NDN_to_DNN (P_NDN w))))
    (hind_NND_via_DNN : ∀ w, F.le F.zero (Q_core (U_NND_to_DNN (P_NND w))))
    (hind_DDN : ∀ w, F.le F.zero (Q_core (P_DDN w)))
    (hind_DND_via_DDN : ∀ w, F.le F.zero (Q_core (U_DND_to_DDN (P_DND w))))
    (hind_NDD_via_DDN : ∀ w, F.le F.zero (Q_core (U_NDD_to_DDN (P_NDD w))))
    (hind_DDD : ∀ w, F.le F.zero (Q_core (P_DDD w))) :
    let e0 := F.sq (F.sq (F.sq (F.sq e0_sixteenth)))
    let c_R := F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    F.lt (F.embedQ cross2d_hi) (F.embedQ lam_star_cross_hi_cert) ∧
    (∀ e : R, F.le F.zero e → F.le e F.one →
      let y := F.add (F.mul (F.embedQ G.a1) e) (F.mul (F.embedQ G.a2) (F.sq e))
      let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ G.a1)) e)
                             (F.mul (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ G.a2)) (F.sq e)))
      F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))) F.zero) ∧
    F.lt (F.add (F.embedQ G.a1) (F.embedQ G.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat G.p_shift) G.q_shift G.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 100)))
               (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ G.mu))
                      (F.sub F.one (F.embedQ G.theta)))))
      F.one ∧
    (∀ u, ell (P_triv (P_NNN u)) = F.zero → F.le F.zero (Q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_full (add (smul a u1) (smul b u2))) F.zero) := by
  intro e0 c_R E_strip tanh_val
  have hcert := certify_cross_3d_geometry F G hpi_lo hpi_hi hgamma_nn hgamma_sq
    he016_nn he016_hi he016_lo htm_nn htm_sq hE8_nn hE8_hi
  have hlam_nn : F.le F.zero (F.embedQ lam_star_cross_hi_cert) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono (by decide)
  have he0_nn : F.le F.zero e0 := F.sq_nonneg _
  have hcR_nn : F.le F.zero c_R :=
    F.mul_nonneg (F.embedNat_nonneg 2) (F.mul_nonneg hlam_nn he0_nn)
  have ha1_nn : F.le F.zero (F.embedQ G.a1) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a1_nonneg
  have ha2_nn : F.le F.zero (F.embedQ G.a2) := by
    rw [← F.embedQ_zero]; exact F.embedQ_le_mono G.a2_nonneg
  have hcore_ker := cross_c2_3_s3_full_space_index_reduction F Q_core
    P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD
    P_triv P_alt P_E2_plus P_E2_minus J_raw_op
    U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN ell
    horth_c2 horth_s3 hJ_scale hunit_NDN hunit_NND hunit_DND hunit_NDD
    hind_NNN_triv hind_NNN_alt hind_NNN_E2_minus hind_NNN_J_in_odd
    hind_DNN hind_NDN_via_DNN hind_NND_via_DNN
    hind_DDN hind_DND_via_DDN hind_NDD_via_DDN hind_DDD
  have hfull_ker : ∀ u, ell (P_triv (P_NNN u)) = F.zero → F.le F.zero (Q_full u) :=
    fun u hu => F.le_trans (hcore_ker u hu) (hcore_lb u)
  have hno2 := no_negative_two_plane_of_linear_kernel_nonneg F add smul
    (fun w => ell (P_triv (P_NNN w))) Q_full u1 u2 hell_lin hfull_ker
  refine ⟨F.embedQ_lt_mono cross2d_hi_lt_lam_star_cross_hi_cert, ?_, hcert.2.1, hcert.2.2,
          hfull_ker, hno2⟩
  intro e he0 he1
  exact riccati_halfline_complete F hcR_nn he0_nn ha1_nn ha2_nn he0 he1
    (F.le_of_lt hcert.1.1) (F.le_of_lt hcert.1.2)

/--
**Theorem 7 (`fichera_cross_theorem_A_primary`):**
Primary 3D Cross uniqueness bridge (`R = 2.0, arm = 3/2, delta = 0.5, n = 10, s = 103/100`)
composing `C_2^3 ⋊ S_3` symmetry reduction with `no_negative_two_plane_of_linear_kernel_nonneg`.
-/
theorem fichera_cross_theorem_A_primary {R H : Type} (F : OrderedField R)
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
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) cross_geom_R20.beta_lo))))
    (add : H → H → H) (smul : R → H → H) (u1 u2 : H)
    (Q_full Q_core : H → R)
    (P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD : H → H)
    (P_triv P_alt P_E2_plus P_E2_minus J_raw_op : H → H)
    (U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN : H → H)
    (ell : H → R)
    (hell_lin : ∀ a b : R, ell (P_triv (P_NNN (add (smul a u1) (smul b u2)))) =
      F.add (F.mul a (ell (P_triv (P_NNN u1)))) (F.mul b (ell (P_triv (P_NNN u2)))))
    (hcore_lb : ∀ u, F.le (Q_core u) (Q_full u))
    (horth_c2 : ∀ w, Q_core w =
      F.add
        (F.add (F.add (Q_core (P_NNN w)) (Q_core (P_DNN w)))
               (F.add (Q_core (P_NDN w)) (Q_core (P_NND w))))
        (F.add (F.add (Q_core (P_DDN w)) (Q_core (P_DND w)))
               (F.add (Q_core (P_NDD w)) (Q_core (P_DDD w)))))
    (horth_s3 : ∀ w, Q_core w =
      F.add (F.add (Q_core (P_triv w)) (Q_core (P_alt w)))
            (F.add (Q_core (P_E2_plus w)) (Q_core (P_E2_minus w))))
    (hJ_scale : ∀ w, Q_core (J_raw_op (P_E2_plus w)) =
                     F.mul (F.embedNat 3) (Q_core (P_E2_plus w)))
    (hunit_NDN : ∀ w, Q_core (P_NDN w) = Q_core (U_NDN_to_DNN (P_NDN w)))
    (hunit_NND : ∀ w, Q_core (P_NND w) = Q_core (U_NND_to_DNN (P_NND w)))
    (hunit_DND : ∀ w, Q_core (P_DND w) = Q_core (U_DND_to_DDN (P_DND w)))
    (hunit_NDD : ∀ w, Q_core (P_NDD w) = Q_core (U_NDD_to_DDN (P_NDD w)))
    (hind_NNN_triv : ∀ w, ell (P_triv (P_NNN w)) = F.zero →
      F.le F.zero (Q_core (P_triv (P_NNN w))))
    (hind_NNN_alt : ∀ w, F.le F.zero (Q_core (P_alt (P_NNN w))))
    (hind_NNN_E2_minus : ∀ w, F.le F.zero (Q_core (P_E2_minus (P_NNN w))))
    (hind_NNN_J_in_odd : ∀ w, F.le F.zero (Q_core (J_raw_op (P_E2_plus (P_NNN w)))))
    (hind_DNN : ∀ w, F.le F.zero (Q_core (P_DNN w)))
    (hind_NDN_via_DNN : ∀ w, F.le F.zero (Q_core (U_NDN_to_DNN (P_NDN w))))
    (hind_NND_via_DNN : ∀ w, F.le F.zero (Q_core (U_NND_to_DNN (P_NND w))))
    (hind_DDN : ∀ w, F.le F.zero (Q_core (P_DDN w)))
    (hind_DND_via_DDN : ∀ w, F.le F.zero (Q_core (U_DND_to_DDN (P_DND w))))
    (hind_NDD_via_DDN : ∀ w, F.le F.zero (Q_core (U_NDD_to_DDN (P_NDD w))))
    (hind_DDD : ∀ w, F.le F.zero (Q_core (P_DDD w))) :
    let e0 := F.sq (F.sq (F.sq (F.sq e0_sixteenth)))
    let c_R := F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    F.lt (F.embedQ cross2d_hi) (F.embedQ lam_star_cross_hi_cert) ∧
    (∀ e : R, F.le F.zero e → F.le e F.one →
      let y := F.add (F.mul (F.embedQ cross_geom_R20.a1) e) (F.mul (F.embedQ cross_geom_R20.a2) (F.sq e))
      let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ cross_geom_R20.a1)) e)
                             (F.mul (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ cross_geom_R20.a2)) (F.sq e)))
      F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))) F.zero) ∧
    F.lt (F.add (F.embedQ cross_geom_R20.a1) (F.embedQ cross_geom_R20.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat cross_geom_R20.p_shift) cross_geom_R20.q_shift cross_geom_R20.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 100)))
               (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ cross_geom_R20.mu))
                      (F.sub F.one (F.embedQ cross_geom_R20.theta)))))
      F.one ∧
    (∀ u, ell (P_triv (P_NNN u)) = F.zero → F.le F.zero (Q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_full (add (smul a u1) (smul b u2))) F.zero) :=
  fichera_cross_theorem_A_for_geom F cross_geom_R20 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he016_nn he016_hi he016_lo htm_nn htm_sq hE8_nn hE8_hi
    add smul u1 u2 Q_full Q_core
    P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD
    P_triv P_alt P_E2_plus P_E2_minus J_raw_op
    U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN ell
    hell_lin hcore_lb horth_c2 horth_s3 hJ_scale hunit_NDN hunit_NND hunit_DND hunit_NDD
    hind_NNN_triv hind_NNN_alt hind_NNN_E2_minus hind_NNN_J_in_odd
    hind_DNN hind_NDN_via_DNN hind_NND_via_DNN
    hind_DDN hind_DND_via_DDN hind_NDD_via_DDN hind_DDD

/--
**Theorem 8 (`fichera_cross_theorem_A_secondary`):**
Secondary 3D Cross uniqueness bridge (`R = 2.5, arm = 2, delta = 0.5, n = 10, s = 41/40`)
composing `C_2^3 ⋊ S_3` symmetry reduction with `no_negative_two_plane_of_linear_kernel_nonneg`.
-/
theorem fichera_cross_theorem_A_secondary {R H : Type} (F : OrderedField R)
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
    (hE8_hi : F.le E_eighth (F.embedQ (expNegTaylor6 (Q.mul (Q.mk' 1 8) cross_geom_R25.beta_lo))))
    (add : H → H → H) (smul : R → H → H) (u1 u2 : H)
    (Q_full Q_core : H → R)
    (P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD : H → H)
    (P_triv P_alt P_E2_plus P_E2_minus J_raw_op : H → H)
    (U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN : H → H)
    (ell : H → R)
    (hell_lin : ∀ a b : R, ell (P_triv (P_NNN (add (smul a u1) (smul b u2)))) =
      F.add (F.mul a (ell (P_triv (P_NNN u1)))) (F.mul b (ell (P_triv (P_NNN u2)))))
    (hcore_lb : ∀ u, F.le (Q_core u) (Q_full u))
    (horth_c2 : ∀ w, Q_core w =
      F.add
        (F.add (F.add (Q_core (P_NNN w)) (Q_core (P_DNN w)))
               (F.add (Q_core (P_NDN w)) (Q_core (P_NND w))))
        (F.add (F.add (Q_core (P_DDN w)) (Q_core (P_DND w)))
               (F.add (Q_core (P_NDD w)) (Q_core (P_DDD w)))))
    (horth_s3 : ∀ w, Q_core w =
      F.add (F.add (Q_core (P_triv w)) (Q_core (P_alt w)))
            (F.add (Q_core (P_E2_plus w)) (Q_core (P_E2_minus w))))
    (hJ_scale : ∀ w, Q_core (J_raw_op (P_E2_plus w)) =
                     F.mul (F.embedNat 3) (Q_core (P_E2_plus w)))
    (hunit_NDN : ∀ w, Q_core (P_NDN w) = Q_core (U_NDN_to_DNN (P_NDN w)))
    (hunit_NND : ∀ w, Q_core (P_NND w) = Q_core (U_NND_to_DNN (P_NND w)))
    (hunit_DND : ∀ w, Q_core (P_DND w) = Q_core (U_DND_to_DDN (P_DND w)))
    (hunit_NDD : ∀ w, Q_core (P_NDD w) = Q_core (U_NDD_to_DDN (P_NDD w)))
    (hind_NNN_triv : ∀ w, ell (P_triv (P_NNN w)) = F.zero →
      F.le F.zero (Q_core (P_triv (P_NNN w))))
    (hind_NNN_alt : ∀ w, F.le F.zero (Q_core (P_alt (P_NNN w))))
    (hind_NNN_E2_minus : ∀ w, F.le F.zero (Q_core (P_E2_minus (P_NNN w))))
    (hind_NNN_J_in_odd : ∀ w, F.le F.zero (Q_core (J_raw_op (P_E2_plus (P_NNN w)))))
    (hind_DNN : ∀ w, F.le F.zero (Q_core (P_DNN w)))
    (hind_NDN_via_DNN : ∀ w, F.le F.zero (Q_core (U_NDN_to_DNN (P_NDN w))))
    (hind_NND_via_DNN : ∀ w, F.le F.zero (Q_core (U_NND_to_DNN (P_NND w))))
    (hind_DDN : ∀ w, F.le F.zero (Q_core (P_DDN w)))
    (hind_DND_via_DDN : ∀ w, F.le F.zero (Q_core (U_DND_to_DDN (P_DND w))))
    (hind_NDD_via_DDN : ∀ w, F.le F.zero (Q_core (U_NDD_to_DDN (P_NDD w))))
    (hind_DDD : ∀ w, F.le F.zero (Q_core (P_DDD w))) :
    let e0 := F.sq (F.sq (F.sq (F.sq e0_sixteenth)))
    let c_R := F.mul (F.embedNat 2) (F.mul (F.embedQ lam_star_cross_hi_cert) e0)
    let E_strip := F.sq (F.sq (F.sq E_eighth))
    let tanh_val := F.div (F.sub F.one E_strip) (F.add F.one E_strip)
    F.lt (F.embedQ cross2d_hi) (F.embedQ lam_star_cross_hi_cert) ∧
    (∀ e : R, F.le F.zero e → F.le e F.one →
      let y := F.add (F.mul (F.embedQ cross_geom_R25.a1) e) (F.mul (F.embedQ cross_geom_R25.a2) (F.sq e))
      let y' := F.neg (F.add (F.mul (F.mul (F.mul (F.embedNat 2) gamma) (F.embedQ cross_geom_R25.a1)) e)
                             (F.mul (F.mul (F.mul (F.embedNat 4) gamma) (F.embedQ cross_geom_R25.a2)) (F.sq e)))
      F.le (F.add (F.add y' (F.sq y)) (F.div (F.mul c_R e) (F.add F.one (F.mul e0 e)))) F.zero) ∧
    F.lt (F.add (F.embedQ cross_geom_R25.a1) (F.embedQ cross_geom_R25.a2)) (F.mul tm tanh_val) ∧
    F.lt
      (F.add (F.embedQ (Q.mk' (Int.ofNat cross_geom_R25.p_shift) cross_geom_R25.q_shift cross_geom_R25.q_shift_pos))
        (F.mul (F.mul (F.add (F.div (F.embedQ (Q.ofInt 3)) (F.sq pi)) (F.embedQ (Q.mk' 1 72)))
                      (F.embedQ (Q.mk' 1 100)))
               (F.div (F.add (F.embedQ lam_star_cross_hi_cert) (F.embedQ cross_geom_R25.mu))
                      (F.sub F.one (F.embedQ cross_geom_R25.theta)))))
      F.one ∧
    (∀ u, ell (P_triv (P_NNN u)) = F.zero → F.le F.zero (Q_full u)) ∧
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_full (add (smul a u1) (smul b u2))) F.zero) :=
  fichera_cross_theorem_A_for_geom F cross_geom_R25 hpi_lo hpi_hi hgamma_nn hgamma_sq
    he016_nn he016_hi he016_lo htm_nn htm_sq hE8_nn hE8_hi
    add smul u1 u2 Q_full Q_core
    P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD
    P_triv P_alt P_E2_plus P_E2_minus J_raw_op
    U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN ell
    hell_lin hcore_lb horth_c2 horth_s3 hJ_scale hunit_NDN hunit_NND hunit_DND hunit_NDD
    hind_NNN_triv hind_NNN_alt hind_NNN_E2_minus hind_NNN_J_in_odd
    hind_DNN hind_NDN_via_DNN hind_NND_via_DNN
    hind_DDN hind_DND_via_DDN hind_NDD_via_DDN hind_DDD

/--
**Theorem 9 (`fichera_cross_theorem_B_enclosure`):**
Certifies the 3D Cross ground-state enclosure `lambda_1(Gamma_3) in [5.09542660, 5.09585860]`
via zero-H^2 Goerisch-Temple at `rho` with `cross2d_lo <= rho <= lam_star_cross`, and proves
strict binding gap `lambda_1(Gamma_3) + 1.414 < lambda_*^Cross`.
-/
theorem fichera_cross_theorem_B_enclosure {R : Type} (F : OrderedField R)
    {lam1 lam_star_cross rho lam_tilde eta0 q_rel c_F r_rel : R}
    (hlam1_pos : F.lt F.zero lam1)
    (hrho_ge : F.le (F.embedQ cross2d_lo) rho)
    (hrho_le : F.le rho lam_star_cross)
    (heta0_nn : F.le F.zero eta0)
    (hfried : F.le eta0 (F.add q_rel (F.mul c_F r_rel)))
    (hspec_int : F.le F.zero
      (F.add (F.sub lam_tilde (F.add lam1 rho))
             (F.mul (F.mul lam1 rho) (F.sq eta0))))
    (hden_gt : F.lt F.one (F.mul rho (F.sq (F.add q_rel (F.mul c_F r_rel)))))
    (hgt_lo : F.le (F.embedQ cross3d_lo)
      (F.div (F.sub rho lam_tilde)
             (F.sub (F.mul rho (F.sq (F.add q_rel (F.mul c_F r_rel)))) F.one)))
    (hrayleigh : F.le lam1 lam_tilde)
    (hgt_hi : F.le lam_tilde (F.embedQ cross3d_hi)) :
    F.le (F.embedQ cross3d_lo) lam1 ∧
    F.le lam1 (F.embedQ cross3d_hi) ∧
    F.lt (F.add lam1 (F.embedQ (Q.mk' 1414 1000))) lam_star_cross ∧
    F.lt lam1 lam_star_cross := by
  have hlb_pos : F.lt F.zero (F.embedQ cross2d_lo) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono cross2d_lo_pos
  have hrho_pos : F.lt F.zero rho := F.lt_of_lt_of_le hlb_pos hrho_ge
  have hgt := goerisch_temple_with_friedrichs F hlam1_pos hrho_pos heta0_nn hfried hspec_int hden_gt
  have h1_lo : F.le (F.embedQ cross3d_lo) lam1 := F.le_trans hgt_lo hgt
  have h1_hi : F.le lam1 (F.embedQ cross3d_hi) := F.le_trans hrayleigh hgt_hi
  have hgap_q : Q.lt (Q.add cross3d_hi (Q.mk' 1414 1000)) cross2d_lo := by decide
  have hgap_r : F.lt (F.add (F.embedQ cross3d_hi) (F.embedQ (Q.mk' 1414 1000))) (F.embedQ cross2d_lo) := by
    rw [← F.embedQ_add]
    exact F.embedQ_lt_mono hgap_q
  have hgap_lam : F.lt (F.add lam1 (F.embedQ (Q.mk' 1414 1000))) lam_star_cross :=
    F.lt_of_le_of_lt (F.add_le_add_right h1_hi _)
      (F.lt_of_lt_of_le hgap_r (F.le_trans hrho_ge hrho_le))
  have h1414_pos : F.lt F.zero (F.embedQ (Q.mk' 1414 1000)) := by
    rw [← F.embedQ_zero]; exact F.embedQ_lt_mono (by decide)
  have hlam_lt : F.lt lam1 lam_star_cross := by
    have hstep := F.add_lt_add_left h1414_pos lam1
    rw [F.add_zero] at hstep
    exact F.lt_trans hstep hgap_lam
  exact ⟨h1_lo, h1_hi, hgap_lam, hlam_lt⟩

/-!
## 4. Unified Cross-to-Layer Binding-Gap Ratio Theorem
-/

/--
**Theorem 10 (`fichera_unified_binding_gap_ratio`):**
Certifies the unit-width binding-gap enclosures, the exact Cross-to-Layer binding-gap ratio
`5.4652 < Delta_Cross / Delta_Layer < 5.5239`, exact general positive dilation invariance,
and all six width-1 to width-2 (`1/4 x`) Layer and Cross Table 1 conversions (planar, ground, and gap).
-/
theorem fichera_unified_binding_gap_ratio {R : Type} (F : OrderedField R)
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
     F.le (F.mul q dC) (F.embedQ (Q.mk' 353657100 1000000000))) :=
  certified_binding_gap_ratio F hL_star_lo hL_star_hi hL_1_lo hL_1_hi
    hC_star_lo hC_star_hi hC_1_lo hC_1_hi

end Fichera
