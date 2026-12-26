import RowConvex
import LieMemoryCancellation

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

def krausStack (Φ : CPTPMap ι ο) (P : Matrix ι ι ℂ) : Matrix ο (Fin Φ.krausLen × ι) ℂ :=
  Matrix.of fun a p => (Φ.kraus p.1 * P) a p.2

theorem krausStack_gram (Φ : CPTPMap ι ο) (P : Matrix ι ι ℂ) :
    krausStack Φ P * (krausStack Φ P)ᴴ = Φ.apply (P * Pᴴ) := by
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change _ = (∑ k : Fin Φ.krausLen, Φ.kraus k * (P * Pᴴ) * (Φ.kraus k)ᴴ) a b
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : Φ.kraus k * (P * Pᴴ) * (Φ.kraus k)ᴴ =
      (Φ.kraus k * P) * (Φ.kraus k * P)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [e,Matrix.mul_apply]
  rfl

theorem krausStack_mul (Φ : CPTPMap ι ο) (P X : Matrix ι ι ℂ) :
    krausStack Φ P * ((1 : Matrix (Fin Φ.krausLen) (Fin Φ.krausLen) ℂ) ⊗ₖ X) =
      krausStack Φ (P * X) := by
  apply Matrix.ext
  rintro i ⟨j,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [krausStack,Matrix.of_apply,kronecker_apply,Matrix.one_apply,ite_mul,
    zero_mul,one_mul,mul_ite,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]
  rw [← Matrix.mul_assoc,Matrix.mul_apply]

theorem krausStack_exp (Φ : CPTPMap ι ο) (P A : Matrix ι ι ℂ) (r : ℝ) :
    krausStack Φ P * exp (r • ((1 : Matrix (Fin Φ.krausLen) (Fin Φ.krausLen) ℂ) ⊗ₖ A)) =
      krausStack Φ (P * exp (r • A)) := by
  have e := exponential_factorSum (0 : Matrix (Fin Φ.krausLen) (Fin Φ.krausLen) ℂ) (r • A)
  rw [factorSum,zero_kronecker,zero_add,exp_zero,kronecker_smul] at e
  rw [e,krausStack_mul]

theorem kraus_half_gram (P : Matrix ι ι ℂ) {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (s : ℝ) :
    P * exp ((s/2) • A) * (P * exp ((s/2) • A))ᴴ = P * exp (s • A) * Pᴴ := by
  rw [conjTranspose_mul,(ha.smul (star_trivial (s/2))).exp.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc P,← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
    show s/2 + s/2 = s by ring]

omit [DecidableEq ο] in
theorem kraus_order {M N : Matrix ο ο ℂ} (h : M ≤ N) (W : Matrix ο ο ℂ) :
    W * M * Wᴴ ≤ W * N * Wᴴ := by
  have e := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same W
  rwa [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at e

omit [DecidableEq ι] in
theorem kraus_gram_order {W D : Matrix ο ο ℂ} (h : W * D = 1) (T : Matrix ο ι ℂ) :
    W * T * (W * T)ᴴ ≤ 1 ↔ T * Tᴴ ≤ D * Dᴴ := by
  have g {κ : Type} [Fintype κ] (A : Matrix ο ο ℂ) (B : Matrix ο κ ℂ) :
      A * (B * Bᴴ) * Aᴴ = A * B * (A * B)ᴴ := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  constructor
  · intro u
    have e := kraus_order u D
    rw [g D (W * T),← Matrix.mul_assoc D W T,mul_eq_one_comm.mp h,
      Matrix.one_mul,Matrix.mul_one] at e
    exact e
  · intro u
    have e := kraus_order u W
    rw [g W T,g W D,h,conjTranspose_one,Matrix.one_mul] at e
    exact e

theorem kraus_row_test (Φ : CPTPMap ι ο) {P A : Matrix ι ι ℂ} {Q B : Matrix ο ο ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hQ : IsUnit Q) (s : ℝ) :
    let T := rowAt ((1 : Matrix (Fin Φ.krausLen) (Fin Φ.krausLen) ℂ) ⊗ₖ A) B
      (Q⁻¹ * krausStack Φ P) s
    T * Tᴴ ≤ 1 ↔
      Φ.apply (P * exp (s • A) * Pᴴ) ≤ Q * exp (s • B) * Qᴴ := by
  have e : exp ((-s/2) • B) * Q⁻¹ * (Q * exp ((s/2) • B)) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Q⁻¹,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ),Matrix.one_mul,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left _).smul_right _),
      ← add_smul,show -s/2 + s/2 = 0 by ring,zero_smul,exp_zero]
  dsimp only [rowAt]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (exp _ * Q⁻¹),krausStack_exp,
    kraus_gram_order e,krausStack_gram,kraus_half_gram P ha,kraus_half_gram Q hb]

theorem kraus_row (Φ : CPTPMap ι ο) {P A : Matrix ι ι ℂ} {Q B : Matrix ο ο ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hQ : IsUnit Q)
    (h0 : Φ.apply (P * Pᴴ) ≤ Q * Qᴴ)
    (h1 : Φ.apply (P * exp A * Pᴴ) ≤ Q * exp B * Qᴴ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Φ.apply (P * exp (s • A) * Pᴴ) ≤ Q * exp (s • B) * Qᴴ := by
  have ht := kraus_row_test Φ (P := P) ha hb hQ
  have a : ((1 : Matrix (Fin Φ.krausLen) (Fin Φ.krausLen) ℂ) ⊗ₖ A).IsHermitian := by
    rw [IsHermitian,conjTranspose_kronecker,conjTranspose_one,ha.eq]
  apply (ht s).mp
  apply row_convex a hb _ _ hs
  · simpa [rowAt] using (ht 0).mpr (by simpa using h0)
  · exact (ht 1).mpr (by simpa using h1)

end LieMemory
