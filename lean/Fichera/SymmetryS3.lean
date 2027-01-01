import Init
import Fichera.Rat
import Fichera.TraceKernel

/-!
# Explicit S_3 Group Algebra, Orthogonal Idempotents, J-Isometry, and Index Reduction

Pure `import Init` formalization of:
1. The 6-element symmetric group `S3` with multiplication, inverse, sign, and group axioms.
2. The exact rational group algebra `QS3 := S3 -> Q` with convolution multiplication,
   involution (`star`), and explicit projections `P_triv`, `P_alt`, `P_even`, `P_odd`,
   `P_E2`, `P_E2_plus`, `P_E2_minus`, and the unscaled isometry `J_raw = c123 - c132`.
3. Kernel-checked proofs of all algebraic identities in `QS3` (partition of unity,
   idempotence, symmetry, pairwise orthogonality, `P_odd = P_alt + P_E2_minus`,
   `J_raw^* = -J_raw`, `J_raw^* * J_raw = 3 * P_E2`, intertwining of `E2^+` and `E2^-`).
4. Abstract ordered-field scalar and conditional operator-level reduction lemmas:
   - `s3_J_raw_preserves_quadratic_form`: given the scalar cycle identity `3*q + 6*r = 0`
     (supplied externally from `B(u + u1 + u2, u + u1 + u2) = 0`), proves `2*q - 2*r = 3*q`;
   - `s3_full_space_index_reduction`: given an orthogonal sector split (`horth`) and operator
     scaling (`hJ_scale`) as explicit hypotheses, transfers `ind_triv <= 1` and `ind_odd = 0`
     to nonnegativity on `{u | ell (P_triv u) = 0}`.
   (Identification of the `QS3` group algebra with an analytic form action is supplied externally.)
-/

namespace Fichera

/-- The 6-element symmetric group `S_3` on coordinates `(x_1, x_2, x_3)`. -/
inductive S3 where
  | id
  | s12
  | s23
  | s13
  | c123
  | c132
  deriving DecidableEq

namespace S3

/-- Exhaustive list of all 6 elements of `S_3`. -/
def all : List S3 := [id, s12, s23, s13, c123, c132]

/-- Group multiplication (composition: `(g * h)(i) = g(h(i))`). -/
def mul : S3 → S3 → S3
  | id,   x    => x
  | x,    id   => x
  | s12,  s12  => id
  | s12,  s23  => c123
  | s12,  s13  => c132
  | s12,  c123 => s23
  | s12,  c132 => s13
  | s23,  s12  => c132
  | s23,  s23  => id
  | s23,  s13  => c123
  | s23,  c123 => s13
  | s23,  c132 => s12
  | s13,  s12  => c123
  | s13,  s23  => c132
  | s13,  s13  => id
  | s13,  c123 => s12
  | s13,  c132 => s23
  | c123, s12  => s13
  | c123, s23  => s12
  | c123, s13  => s23
  | c123, c123 => c132
  | c123, c132 => id
  | c132, s12  => s23
  | c132, s23  => s13
  | c132, s13  => s12
  | c132, c123 => id
  | c132, c132 => c123

/-- Group inverse in `S_3`. -/
def inv : S3 → S3
  | id   => id
  | s12  => s12
  | s23  => s23
  | s13  => s13
  | c123 => c132
  | c132 => c123

/-- Sign homomorphism `sgn : S_3 -> {+1, -1}`. -/
def sgn : S3 → Int
  | id   => 1
  | c123 => 1
  | c132 => 1
  | s12  => -1
  | s23  => -1
  | s13  => -1

theorem mul_assoc (a b c : S3) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem id_mul (a : S3) : mul id a = a := by
  cases a <;> rfl

theorem mul_id (a : S3) : mul a id = a := by
  cases a <;> rfl

theorem mul_inv (a : S3) : mul a (inv a) = id := by
  cases a <;> rfl

theorem inv_mul (a : S3) : mul (inv a) a = id := by
  cases a <;> rfl

theorem inv_inv (a : S3) : inv (inv a) = a := by
  cases a <;> rfl

theorem inv_mul_rev (a b : S3) : inv (mul a b) = mul (inv b) (inv a) := by
  cases a <;> cases b <;> rfl

theorem sgn_mul (a b : S3) : sgn (mul a b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

theorem sgn_inv (a : S3) : sgn (inv a) = sgn a := by
  cases a <;> rfl

theorem s12_conj_c123 : mul (mul s12 c123) s12 = c132 := rfl
theorem s12_conj_c132 : mul (mul s12 c132) s12 = c123 := rfl

end S3

/-!
## Exact Rational Group Algebra `QS3 := S3 -> Q`
-/

/-- The rational group algebra `Q[S_3]` represented as functions `S3 -> Q`. -/
abbrev QS3 := S3 → Q

namespace QS3

/-- Exact coefficientwise equivalence in `Q[S_3]`. -/
def equiv (x y : QS3) : Prop :=
  Q.equiv (x S3.id)   (y S3.id)   ∧
  Q.equiv (x S3.s12)  (y S3.s12)  ∧
  Q.equiv (x S3.s23)  (y S3.s23)  ∧
  Q.equiv (x S3.s13)  (y S3.s13)  ∧
  Q.equiv (x S3.c123) (y S3.c123) ∧
  Q.equiv (x S3.c132) (y S3.c132)

instance instDecidableEquiv (x y : QS3) : Decidable (equiv x y) :=
  inferInstanceAs (Decidable (
    Q.equiv (x S3.id)   (y S3.id)   ∧
    Q.equiv (x S3.s12)  (y S3.s12)  ∧
    Q.equiv (x S3.s23)  (y S3.s23)  ∧
    Q.equiv (x S3.s13)  (y S3.s13)  ∧
    Q.equiv (x S3.c123) (y S3.c123) ∧
    Q.equiv (x S3.c132) (y S3.c132)))

theorem equiv_iff_forall (x y : QS3) : equiv x y ↔ ∀ g : S3, Q.equiv (x g) (y g) := by
  constructor
  · intro h g
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    cases g
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · intro h
    exact ⟨h S3.id, h S3.s12, h S3.s23, h S3.s13, h S3.c123, h S3.c132⟩

/-- Zero element of `Q[S_3]`. -/
def zero : QS3 := fun _ => Q.zero

/-- Basis element `delta_h` of `Q[S_3]`. -/
def basis (h : S3) : QS3 := fun g => if g = h then Q.one else Q.zero

/-- Multiplicative identity `e = delta_id`. -/
def one : QS3 := basis S3.id

/-- Pointwise addition in `Q[S_3]`. -/
def add (x y : QS3) : QS3 := fun g => Q.add (x g) (y g)

/-- Pointwise negation in `Q[S_3]`. -/
def neg (x : QS3) : QS3 := fun g => Q.neg (x g)

/-- Pointwise subtraction in `Q[S_3]`. -/
def sub (x y : QS3) : QS3 := fun g => Q.sub (x g) (y g)

/-- Scalar multiplication by `c : Q`. -/
def smul (c : Q) (x : QS3) : QS3 := fun g => Q.mul c (x g)

/-- Involution (adjoint / transpose) `(x^*)(g) = x(g^{-1})`. -/
def star (x : QS3) : QS3 := fun g => x (S3.inv g)

/-- Exact finite sum over all 6 elements of `S_3`. -/
def sumS3 (f : S3 → Q) : Q :=
  Q.add (f S3.id)
    (Q.add (f S3.s12)
      (Q.add (f S3.s23)
        (Q.add (f S3.s13)
          (Q.add (f S3.c123) (f S3.c132)))))

/-- Convolution multiplication `(x * y)(g) = sum_{h in S3} x(h) * y(h^{-1} * g)`. -/
def mul (x y : QS3) : QS3 :=
  fun g => sumS3 (fun h => Q.mul (x h) (y (S3.mul (S3.inv h) g)))

/-!
### Explicit Sector Projections and the `J_raw` Intertwining Isometry
-/

/-- Trivial (fully symmetric) projection: `P_triv = (1/6) sum_{g in S3} g`. -/
def P_triv : QS3 := fun _ => Q.mk' 1 6

/-- Alternating projection: `P_alt = (1/6) sum_{g in S3} sgn(g) g`. -/
def P_alt : QS3 := fun g => Q.mk' (S3.sgn g) 6

/-- Transposition-odd projection: `P_odd = (1/2)(e - s12)`. -/
def P_odd : QS3 := smul (Q.mk' 1 2) (sub one (basis S3.s12))

/-- Transposition-even projection: `P_even = (1/2)(e + s12)`. -/
def P_even : QS3 := smul (Q.mk' 1 2) (add one (basis S3.s12))

/-- Standard 2D irrep projection: `P_E2 = e - P_triv - P_alt`. -/
def P_E2 : QS3 := sub (sub one P_triv) P_alt

/-- Even sub-projection of `E_2`: `P_E2_plus = P_even * P_E2`. -/
def P_E2_plus : QS3 := mul P_even P_E2

/-- Odd sub-projection of `E_2`: `P_E2_minus = P_odd * P_E2`. -/
def P_E2_minus : QS3 := mul P_odd P_E2

/-- Unscaled isometry `J_raw = c123 - c132 = sqrt(3) * J`. -/
def J_raw : QS3 := sub (basis S3.c123) (basis S3.c132)

/-!
### Kernel-Checked Exact Group-Algebra Identities (Complete Proofs, Zero `Classical.choice`)
-/

-- 1. Partition of unity & central decomposition
theorem partition_of_unity :
    equiv (add (add P_triv P_alt) (add P_E2_plus P_E2_minus)) one := by decide

theorem P_triv_add_P_alt_cycles :
    equiv (add P_triv P_alt)
          (smul (Q.mk' 1 3) (add one (add (basis S3.c123) (basis S3.c132)))) := by decide

theorem P_even_comm_P_E2 : equiv (mul P_even P_E2) (mul P_E2 P_even) := by decide
theorem P_odd_comm_P_E2 : equiv (mul P_odd P_E2) (mul P_E2 P_odd) := by decide

-- 2. Odd-sector decomposition: P_odd = P_alt + P_E2_minus
theorem P_odd_decomp : equiv P_odd (add P_alt P_E2_minus) := by decide
theorem P_even_decomp : equiv P_even (add P_triv P_E2_plus) := by decide

-- 3. Idempotence (P^2 = P) of all projections
theorem P_triv_idem : equiv (mul P_triv P_triv) P_triv := by decide
theorem P_alt_idem : equiv (mul P_alt P_alt) P_alt := by decide
theorem P_E2_idem : equiv (mul P_E2 P_E2) P_E2 := by decide
theorem P_E2_plus_idem : equiv (mul P_E2_plus P_E2_plus) P_E2_plus := by decide
theorem P_E2_minus_idem : equiv (mul P_E2_minus P_E2_minus) P_E2_minus := by decide
theorem P_even_idem : equiv (mul P_even P_even) P_even := by decide
theorem P_odd_idem : equiv (mul P_odd P_odd) P_odd := by decide

-- 4. Self-adjointness / symmetry (P^* = P) of all projections
theorem P_triv_star : equiv (star P_triv) P_triv := by decide
theorem P_alt_star : equiv (star P_alt) P_alt := by decide
theorem P_E2_star : equiv (star P_E2) P_E2 := by decide
theorem P_E2_plus_star : equiv (star P_E2_plus) P_E2_plus := by decide
theorem P_E2_minus_star : equiv (star P_E2_minus) P_E2_minus := by decide
theorem P_even_star : equiv (star P_even) P_even := by decide
theorem P_odd_star : equiv (star P_odd) P_odd := by decide

-- 5. Pairwise orthogonality of all 4 sector projections (all 12 ordered off-diagonal pairs)
theorem orth_triv_alt : equiv (mul P_triv P_alt) zero := by decide
theorem orth_alt_triv : equiv (mul P_alt P_triv) zero := by decide
theorem orth_triv_E2_plus : equiv (mul P_triv P_E2_plus) zero := by decide
theorem orth_E2_plus_triv : equiv (mul P_E2_plus P_triv) zero := by decide
theorem orth_triv_E2_minus : equiv (mul P_triv P_E2_minus) zero := by decide
theorem orth_E2_minus_triv : equiv (mul P_E2_minus P_triv) zero := by decide
theorem orth_alt_E2_plus : equiv (mul P_alt P_E2_plus) zero := by decide
theorem orth_E2_plus_alt : equiv (mul P_E2_plus P_alt) zero := by decide
theorem orth_alt_E2_minus : equiv (mul P_alt P_E2_minus) zero := by decide
theorem orth_E2_minus_alt : equiv (mul P_E2_minus P_alt) zero := by decide
theorem orth_E2_plus_E2_minus : equiv (mul P_E2_plus P_E2_minus) zero := by decide
theorem orth_E2_minus_E2_plus : equiv (mul P_E2_minus P_E2_plus) zero := by decide

-- 6. Explicit J_raw = c123 - c132 isometry and intertwining identities
theorem J_raw_skew : equiv (star J_raw) (neg J_raw) := by decide
theorem J_raw_star_mul_J_raw : equiv (mul (star J_raw) J_raw) (smul (Q.ofInt 3) P_E2) := by decide
theorem J_raw_sq : equiv (mul J_raw J_raw) (smul (Q.ofInt (-3)) P_E2) := by decide
theorem J_raw_intertwine_plus : equiv (mul J_raw P_E2_plus) (mul P_E2_minus J_raw) := by decide
theorem J_raw_intertwine_minus : equiv (mul J_raw P_E2_minus) (mul P_E2_plus J_raw) := by decide
theorem J_raw_annihilates_triv : equiv (mul J_raw P_triv) zero := by decide
theorem J_raw_annihilates_alt : equiv (mul J_raw P_alt) zero := by decide

/-- Bundle of all `Q[S_3]` algebra identities for concise downstream reference. -/
theorem qs3_all_identities :
    equiv (add (add P_triv P_alt) (add P_E2_plus P_E2_minus)) one ∧
    equiv P_odd (add P_alt P_E2_minus) ∧
    equiv (star J_raw) (neg J_raw) ∧
    equiv (mul (star J_raw) J_raw) (smul (Q.ofInt 3) P_E2) ∧
    equiv (mul J_raw P_E2_plus) (mul P_E2_minus J_raw) ∧
    equiv (mul J_raw P_E2_minus) (mul P_E2_plus J_raw) :=
  ⟨partition_of_unity, P_odd_decomp, J_raw_skew, J_raw_star_mul_J_raw,
   J_raw_intertwine_plus, J_raw_intertwine_minus⟩

end QS3

/-!
## Abstract Ordered-Field Quadratic Form Preservation & Full-Space `S_3` Index Reduction
-/

section S3QuadraticForm

variable {R : Type} (F : OrderedField R)

/--
**Scalar Algebraic Step for `Q(J_raw u) = 3 * Q(u)` on `E_2`:**
Quantified directly over scalars `q, r : R`: given `hcycle : 3*q + 6*r = 0`, proves
`2*q - 2*r = 3*q`. (Externally, for an `S_3`-invariant symmetric bilinear form `B` and
`u in E_2` satisfying `u + u1 + u2 = 0`, setting `q = B(u, u)` and `r = B(u, u1)` gives
`3*q + 6*r = 0` and `B(u1 - u2, u1 - u2) = 2*q - 2*r = 3*q`.)
-/
theorem s3_J_raw_preserves_quadratic_form {q r : R}
    -- From B(u + u1 + u2, u + u1 + u2) = 0 with B(ui,ui) = q and B(ui,uj) = r (i != j):
    -- 3*q + 6*r = 0, where 3 = embedNat 3 and 6 = embedNat 6
    (hcycle : F.add (F.mul (F.embedNat 3) q) (F.mul (F.embedNat 6) r) = F.zero) :
    -- B(u1 - u2, u1 - u2) = q - 2*r + q = 3*q
    F.sub (F.add q q) (F.mul (F.embedNat 2) r) = F.mul (F.embedNat 3) q := by
  have h3_pos : F.lt F.zero (F.embedNat 3) := F.embedNat_pos (by decide)
  have h3_ne : F.embedNat 3 ≠ F.zero := F.ne_zero_of_pos h3_pos
  -- Rewrite 6*r = 3*(2*r)
  have h6 : F.mul (F.embedNat 6) r = F.mul (F.embedNat 3) (F.mul (F.embedNat 2) r) := by
    have e6 : (6 : Nat) = 3 * 2 := rfl
    rw [e6, F.embedNat_mul, F.mul_assoc]
  rw [h6, ← F.left_distrib] at hcycle
  -- Since 3 != 0 and 3 * (q + 2*r) = 0, we have q + 2*r = 0, so -(2*r) = q
  have hq2r : F.add q (F.mul (F.embedNat 2) r) = F.zero := by
    have h := congrArg (F.mul (F.inv (F.embedNat 3))) hcycle
    rw [← F.mul_assoc, F.inv_mul_cancel h3_ne, F.one_mul, F.mul_zero] at h
    exact h
  have hneg2r : F.neg (F.mul (F.embedNat 2) r) = q := by
    have h1 := F.neg_unique (F.add_comm q (F.mul (F.embedNat 2) r) ▸ hq2r)
    exact h1.symm
  rw [F.sub_eq_add_neg, hneg2r]
  -- (q + q) + q = 3 * q
  have h3q : F.mul (F.embedNat 3) q = F.add (F.add q q) q := by
    change F.mul (F.add (F.add (F.add F.zero F.one) F.one) F.one) q = F.add (F.add q q) q
    rw [F.zero_add, F.right_distrib, F.right_distrib, F.one_mul]
  exact h3q.symm

/--
**Nonnegativity Transfer from `E_2^-` to `E_2^+` via `J_raw`:**
If `Q(J_raw u) = 3 * Q(u)` and `Q(J_raw u) >= 0` (since `J_raw u in E_2^- subset Odd`),
then `Q(u) >= 0`.
-/
theorem s3_nonneg_E2_plus_of_E2_minus {q_u q_Ju : R}
    (hJ : q_Ju = F.mul (F.embedNat 3) q_u)
    (hJu_nn : F.le F.zero q_Ju) :
    F.le F.zero q_u := by
  have h3_pos : F.lt F.zero (F.embedNat 3) := F.embedNat_pos (by decide)
  rw [hJ, F.mul_comm] at hJu_nn
  apply F.le_of_mul_le_mul_of_pos_right h3_pos
  rw [F.zero_mul]
  exact hJu_nn

/--
**Conditional Full-Space `S_3` Index Reduction Lemma:**
Accepts as explicit hypotheses an orthogonal sector decomposition `horth`, the `J_raw`
scaling relation `hJ_scale : Q(J_raw (P_E2_plus u)) = 3 * Q(P_E2_plus u)`, codimension-1
nonnegativity on the trivial sector (`hind_triv`), and nonnegativity on `Alt`, `E2^-`,
and the `J_raw`-image of `E2^+` (`hind_alt`, `hind_E2_minus`, `hind_J_in_odd`).
Concludes `Q(u) >= 0` on `{u | ell (P_triv u) = 0}`.
-/
theorem s3_full_space_index_reduction {H : Type}
    (Q_form : H → R)
    (P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op : H → H)
    (ell : H → R)
    (horth : ∀ u, Q_form u =
      F.add (F.add (Q_form (P_triv_op u)) (Q_form (P_alt_op u)))
            (F.add (Q_form (P_E2_plus_op u)) (Q_form (P_E2_minus_op u))))
    (hJ_scale : ∀ u, Q_form (J_raw_op (P_E2_plus_op u)) =
                     F.mul (F.embedNat 3) (Q_form (P_E2_plus_op u)))
    (hind_triv : ∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_form (P_triv_op u)))
    (hind_alt : ∀ u, F.le F.zero (Q_form (P_alt_op u)))
    (hind_E2_minus : ∀ u, F.le F.zero (Q_form (P_E2_minus_op u)))
    (hind_J_in_odd : ∀ u, F.le F.zero (Q_form (J_raw_op (P_E2_plus_op u)))) :
    ∀ u, ell (P_triv_op u) = F.zero → F.le F.zero (Q_form u) := by
  intro u hu
  rw [horth u]
  have h1 : F.le F.zero (Q_form (P_triv_op u)) := hind_triv u hu
  have h2 : F.le F.zero (Q_form (P_alt_op u)) := hind_alt u
  have h3 : F.le F.zero (Q_form (P_E2_plus_op u)) :=
    s3_nonneg_E2_plus_of_E2_minus F (hJ_scale u) (hind_J_in_odd u)
  have h4 : F.le F.zero (Q_form (P_E2_minus_op u)) := hind_E2_minus u
  have h12 : F.le F.zero (F.add (Q_form (P_triv_op u)) (Q_form (P_alt_op u))) := by
    have h := F.add_le_add h1 h2; rw [F.zero_add] at h; exact h
  have h34 : F.le F.zero (F.add (Q_form (P_E2_plus_op u)) (Q_form (P_E2_minus_op u))) := by
    have h := F.add_le_add h3 h4; rw [F.zero_add] at h; exact h
  have h1234 := F.add_le_add h12 h34
  rw [F.zero_add] at h1234
  exact h1234

/--
**Layer Full-Space `S_3` No-Negative-2-Plane Obstruction:**
Composes `s3_full_space_index_reduction` directly with `no_negative_two_plane_of_linear_kernel_nonneg`.
-/
theorem s3_no_negative_two_plane {H : Type}
    (add : H → H → H) (smul : R → H → H)
    (Q_form : H → R)
    (P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op J_raw_op : H → H)
    (ell : H → R) (u v : H)
    (hell_lin : ∀ a b : R, ell (P_triv_op (add (smul a u) (smul b v))) =
      F.add (F.mul a (ell (P_triv_op u))) (F.mul b (ell (P_triv_op v))))
    (horth : ∀ w, Q_form w =
      F.add (F.add (Q_form (P_triv_op w)) (Q_form (P_alt_op w)))
            (F.add (Q_form (P_E2_plus_op w)) (Q_form (P_E2_minus_op w))))
    (hJ_scale : ∀ w, Q_form (J_raw_op (P_E2_plus_op w)) =
                     F.mul (F.embedNat 3) (Q_form (P_E2_plus_op w)))
    (hind_triv : ∀ w, ell (P_triv_op w) = F.zero → F.le F.zero (Q_form (P_triv_op w)))
    (hind_alt : ∀ w, F.le F.zero (Q_form (P_alt_op w)))
    (hind_E2_minus : ∀ w, F.le F.zero (Q_form (P_E2_minus_op w)))
    (hind_J_in_odd : ∀ w, F.le F.zero (Q_form (J_raw_op (P_E2_plus_op w)))) :
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_form (add (smul a u) (smul b v))) F.zero) :=
  no_negative_two_plane_of_linear_kernel_nonneg F add smul (fun w => ell (P_triv_op w)) Q_form u v
    hell_lin
    (s3_full_space_index_reduction F Q_form P_triv_op P_alt_op P_E2_plus_op P_E2_minus_op
      J_raw_op ell horth hJ_scale hind_triv hind_alt hind_E2_minus hind_J_in_odd)

end S3QuadraticForm

/-!
## 3D Cross `C_2^3 ⋊ S_3` Orthogonal Splitting & Full-Space Index Reduction
-/

section CrossC23S3

variable {R : Type} (F : OrderedField R)

/--
**3D Cross `C_2^3 ⋊ S_3` Full-Space Index Reduction Theorem:**
Under coordinate reflections `C_2^3`, `H_0^1(Gamma_3)` splits orthogonally into 8 parity sectors:
- `NNN` (further split by `S_3` into `NNN_triv + NNN_alt + NNN_E2_plus + NNN_E2_minus`),
- `DNN`, `NDN`, `NND` (3 unitarily equivalent sectors under `S_3` permutations `U_12`, `U_13`),
- `DDN`, `DND`, `NDD` (3 unitarily equivalent sectors under `S_3` permutations `V_23`, `V_13`),
- `DDD`.

Given:
1. `Q >= 0` on `ker(ell)` inside `NNN_triv`,
2. `Q >= 0` on `NNN_odd` (controlling `NNN_alt`, `NNN_E2_minus`, and via `J_raw` also `NNN_E2_plus`),
3. `Q >= 0` on `DNN` (transferred by unitary equivalence to `NDN` and `NND`),
4. `Q >= 0` on `DDN` (transferred by unitary equivalence to `DND` and `NDD`),
5. `Q >= 0` on `DDD`,
we conclude `Q(u) >= 0` on the entire codimension-1 subspace `{u | ell (P_NNN_triv u) = 0}`!
-/
theorem cross_c2_3_s3_full_space_index_reduction {H : Type}
    (Q_form : H → R)
    -- 8 C_2^3 parity projections
    (P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD : H → H)
    -- S_3 sub-projections & J_raw isometry acting on the NNN sector
    (P_triv P_alt P_E2_plus P_E2_minus J_raw_op : H → H)
    -- Unitary coordinate-permutation transfers into canonical DNN and DDN representatives
    (U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN : H → H)
    (ell : H → R)
    -- 8-sector C_2^3 orthogonality
    (horth_c2 : ∀ u, Q_form u =
      F.add
        (F.add (F.add (Q_form (P_NNN u)) (Q_form (P_DNN u)))
               (F.add (Q_form (P_NDN u)) (Q_form (P_NND u))))
        (F.add (F.add (Q_form (P_DDN u)) (Q_form (P_DND u)))
               (F.add (Q_form (P_NDD u)) (Q_form (P_DDD u)))))
    -- S_3 orthogonality inside NNN
    (horth_s3 : ∀ w, Q_form w =
      F.add (F.add (Q_form (P_triv w)) (Q_form (P_alt w)))
            (F.add (Q_form (P_E2_plus w)) (Q_form (P_E2_minus w))))
    (hJ_scale : ∀ w, Q_form (J_raw_op (P_E2_plus w)) =
                     F.mul (F.embedNat 3) (Q_form (P_E2_plus w)))
    -- Unitary equivalence of the 3 DNN-type and 3 DDN-type sectors
    (hunit_NDN : ∀ u, Q_form (P_NDN u) = Q_form (U_NDN_to_DNN (P_NDN u)))
    (hunit_NND : ∀ u, Q_form (P_NND u) = Q_form (U_NND_to_DNN (P_NND u)))
    (hunit_DND : ∀ u, Q_form (P_DND u) = Q_form (U_DND_to_DDN (P_DND u)))
    (hunit_NDD : ∀ u, Q_form (P_NDD u) = Q_form (U_NDD_to_DDN (P_NDD u)))
    -- Sector nonnegativity hypotheses
    (hind_NNN_triv : ∀ u, ell (P_triv (P_NNN u)) = F.zero →
      F.le F.zero (Q_form (P_triv (P_NNN u))))
    (hind_NNN_alt : ∀ u, F.le F.zero (Q_form (P_alt (P_NNN u))))
    (hind_NNN_E2_minus : ∀ u, F.le F.zero (Q_form (P_E2_minus (P_NNN u))))
    (hind_NNN_J_in_odd : ∀ u, F.le F.zero (Q_form (J_raw_op (P_E2_plus (P_NNN u)))))
    (hind_DNN : ∀ u, F.le F.zero (Q_form (P_DNN u)))
    (hind_NDN_via_DNN : ∀ u, F.le F.zero (Q_form (U_NDN_to_DNN (P_NDN u))))
    (hind_NND_via_DNN : ∀ u, F.le F.zero (Q_form (U_NND_to_DNN (P_NND u))))
    (hind_DDN : ∀ u, F.le F.zero (Q_form (P_DDN u)))
    (hind_DND_via_DDN : ∀ u, F.le F.zero (Q_form (U_DND_to_DDN (P_DND u))))
    (hind_NDD_via_DDN : ∀ u, F.le F.zero (Q_form (U_NDD_to_DDN (P_NDD u))))
    (hind_DDD : ∀ u, F.le F.zero (Q_form (P_DDD u))) :
    ∀ u, ell (P_triv (P_NNN u)) = F.zero → F.le F.zero (Q_form u) := by
  intro u hu
  have add_nn : ∀ {x y : R}, F.le F.zero x → F.le F.zero y → F.le F.zero (F.add x y) := by
    intro x y hx hy
    have h := F.add_le_add hx hy
    rw [F.zero_add] at h
    exact h
  have hNNN : F.le F.zero (Q_form (P_NNN u)) := by
    rw [horth_s3 (P_NNN u)]
    have h1 := hind_NNN_triv u hu
    have h2 := hind_NNN_alt u
    have h3 := s3_nonneg_E2_plus_of_E2_minus F (hJ_scale (P_NNN u)) (hind_NNN_J_in_odd u)
    have h4 := hind_NNN_E2_minus u
    exact add_nn (add_nn h1 h2) (add_nn h3 h4)
  have hDNN : F.le F.zero (Q_form (P_DNN u)) := hind_DNN u
  have hNDN : F.le F.zero (Q_form (P_NDN u)) := by
    rw [hunit_NDN u]; exact hind_NDN_via_DNN u
  have hNND : F.le F.zero (Q_form (P_NND u)) := by
    rw [hunit_NND u]; exact hind_NND_via_DNN u
  have hDDN : F.le F.zero (Q_form (P_DDN u)) := hind_DDN u
  have hDND : F.le F.zero (Q_form (P_DND u)) := by
    rw [hunit_DND u]; exact hind_DND_via_DDN u
  have hNDD : F.le F.zero (Q_form (P_NDD u)) := by
    rw [hunit_NDD u]; exact hind_NDD_via_DDN u
  have hDDD : F.le F.zero (Q_form (P_DDD u)) := hind_DDD u
  rw [horth_c2 u]
  exact add_nn (add_nn (add_nn hNNN hDNN) (add_nn hNDN hNND))
               (add_nn (add_nn hDDN hDND) (add_nn hNDD hDDD))

/--
**3D Cross `C_2^3 ⋊ S_3` No-Negative-2-Plane Obstruction:**
Composes `cross_c2_3_s3_full_space_index_reduction` directly with
`no_negative_two_plane_of_linear_kernel_nonneg`.
-/
theorem cross_c2_3_s3_no_negative_two_plane {H : Type}
    (add : H → H → H) (smul : R → H → H)
    (Q_form : H → R)
    (P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD : H → H)
    (P_triv P_alt P_E2_plus P_E2_minus J_raw_op : H → H)
    (U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN : H → H)
    (ell : H → R) (u v : H)
    (hell_lin : ∀ a b : R, ell (P_triv (P_NNN (add (smul a u) (smul b v)))) =
      F.add (F.mul a (ell (P_triv (P_NNN u)))) (F.mul b (ell (P_triv (P_NNN v)))))
    (horth_c2 : ∀ w, Q_form w =
      F.add
        (F.add (F.add (Q_form (P_NNN w)) (Q_form (P_DNN w)))
               (F.add (Q_form (P_NDN w)) (Q_form (P_NND w))))
        (F.add (F.add (Q_form (P_DDN w)) (Q_form (P_DND w)))
               (F.add (Q_form (P_NDD w)) (Q_form (P_DDD w)))))
    (horth_s3 : ∀ w, Q_form w =
      F.add (F.add (Q_form (P_triv w)) (Q_form (P_alt w)))
            (F.add (Q_form (P_E2_plus w)) (Q_form (P_E2_minus w))))
    (hJ_scale : ∀ w, Q_form (J_raw_op (P_E2_plus w)) =
                     F.mul (F.embedNat 3) (Q_form (P_E2_plus w)))
    (hunit_NDN : ∀ w, Q_form (P_NDN w) = Q_form (U_NDN_to_DNN (P_NDN w)))
    (hunit_NND : ∀ w, Q_form (P_NND w) = Q_form (U_NND_to_DNN (P_NND w)))
    (hunit_DND : ∀ w, Q_form (P_DND w) = Q_form (U_DND_to_DDN (P_DND w)))
    (hunit_NDD : ∀ w, Q_form (P_NDD w) = Q_form (U_NDD_to_DDN (P_NDD w)))
    (hind_NNN_triv : ∀ w, ell (P_triv (P_NNN w)) = F.zero →
      F.le F.zero (Q_form (P_triv (P_NNN w))))
    (hind_NNN_alt : ∀ w, F.le F.zero (Q_form (P_alt (P_NNN w))))
    (hind_NNN_E2_minus : ∀ w, F.le F.zero (Q_form (P_E2_minus (P_NNN w))))
    (hind_NNN_J_in_odd : ∀ w, F.le F.zero (Q_form (J_raw_op (P_E2_plus (P_NNN w)))))
    (hind_DNN : ∀ w, F.le F.zero (Q_form (P_DNN w)))
    (hind_NDN_via_DNN : ∀ w, F.le F.zero (Q_form (U_NDN_to_DNN (P_NDN w))))
    (hind_NND_via_DNN : ∀ w, F.le F.zero (Q_form (U_NND_to_DNN (P_NND w))))
    (hind_DDN : ∀ w, F.le F.zero (Q_form (P_DDN w)))
    (hind_DND_via_DDN : ∀ w, F.le F.zero (Q_form (U_DND_to_DDN (P_DND w))))
    (hind_NDD_via_DDN : ∀ w, F.le F.zero (Q_form (U_NDD_to_DDN (P_NDD w))))
    (hind_DDD : ∀ w, F.le F.zero (Q_form (P_DDD w))) :
    ¬ (∀ a b : R, (a ≠ F.zero ∨ b ≠ F.zero) →
        F.lt (Q_form (add (smul a u) (smul b v))) F.zero) :=
  no_negative_two_plane_of_linear_kernel_nonneg F add smul
    (fun w => ell (P_triv (P_NNN w))) Q_form u v hell_lin
    (cross_c2_3_s3_full_space_index_reduction F Q_form
      P_NNN P_DNN P_NDN P_NND P_DDN P_DND P_NDD P_DDD
      P_triv P_alt P_E2_plus P_E2_minus J_raw_op
      U_NDN_to_DNN U_NND_to_DNN U_DND_to_DDN U_NDD_to_DDN ell
      horth_c2 horth_s3 hJ_scale hunit_NDN hunit_NND hunit_DND hunit_NDD
      hind_NNN_triv hind_NNN_alt hind_NNN_E2_minus hind_NNN_J_in_odd
      hind_DNN hind_NDN_via_DNN hind_NND_via_DNN
      hind_DDN hind_DND_via_DDN hind_NDD_via_DDN hind_DDD)

end CrossC23S3

end Fichera
