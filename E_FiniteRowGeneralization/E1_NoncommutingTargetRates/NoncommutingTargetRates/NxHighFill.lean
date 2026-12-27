import NxHighDegree

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

scoped notation "HighFill" => (fun {I : Type} (J : Type) [DecidableEq J] (z : I → ℂ) =>
  Matrix.of fun (a : I × J) (b : J) => z (Prod.fst a) * (1:Sq J) (Prod.snd a) b)

omit [DecidableEq I] in
theorem high_fill_gram (J : Type) [Fintype J] [DecidableEq J]
    {z : I → ℂ} (hz : star z ⬝ᵥ z = 1) :
    (HighFill J z)ᴴ * HighFill J z = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,of_apply,
    Matrix.one_apply,mul_one,mul_zero,apply_ite,ite_mul]
  by_cases h : i = j
  · subst j
    simpa [dotProduct] using hz
  simp [h,Ne.symm h]

omit [DecidableEq I] in
theorem high_fill_fix {z : I → ℂ} {A : Sq I} (ha : A *ᵥ z = z) (B : Sq J) :
    (A ⊗ₖ B) * HighFill J z = HighFill J z * B := by
  ext ⟨a,b⟩ c
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,of_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp only [sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
  have h := congrFun ha a
  change ∑ i, A a i * z i = z a at h
  exact (sum_congr rfl fun i _ => mul_right_comm _ _ _).trans (by rw [← sum_mul,h])

scoped notation "HighPow" => (fun {D : Type} (s : ℕ) (x : D → ℂ) =>
  fun z : Fin s → D => ∏ i, x (z i))

omit [DecidableEq D] in
theorem high_pow_gram (s : ℕ) {x : D → ℂ} (hx : star x ⬝ᵥ x = 1) :
    star (HighPow s x) ⬝ᵥ HighPow s x = 1 := by
  have h := Fintype.prod_sum (fun _ : Fin s => fun i : D => star (x i) * x i)
  change (∏ _ : Fin s, star x ⬝ᵥ x) = _ at h
  rw [hx,prod_const_one] at h
  simp only [dotProduct,Pi.star_apply,star_prod,← prod_mul_distrib]
  exact h.symm

omit [DecidableEq D] in
theorem high_pow_fix (s : ℕ) {x : D → ℂ} (hx : P *ᵥ x = x) :
    Tens s P *ᵥ HighPow s x = HighPow s x := by
  funext z
  have h := Fintype.prod_sum (fun j : Fin s => fun i : D => P (z j) i * x i)
  change (∏ j, (P *ᵥ x) (z j)) = _ at h
  rw [hx] at h
  change (∑ y : Fin s → D, (∏ j, P (z j) (y j)) * (∏ j, x (y j))) = _
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun y _ => prod_mul_distrib.symm

theorem high_fill_expand (z : I → ℂ) (M : Matrix J (I × J) ℂ) :
    HighFill J z * M = ∑ i : I,
      (Matrix.of fun a b : I => if i = b then z a else 0) ⊗ₖ
        M.submatrix id (fun y => (i,y)) := by
  ext ⟨a,b⟩ ⟨x,y⟩
  simp [Matrix.mul_apply,Matrix.one_apply,Matrix.sum_apply,ite_mul,mul_ite]

theorem HighSplit.fill_degree (u : HighSplit S s n) (z : Z → ℂ)
    (M : Matrix Y (Z × Y) ℂ)
    (h : ∀ i, M.submatrix id (fun y => (i,y)) ∈ degreeSpace D n g) :
    (HighFill Y z * M).submatrix (u.word D) (u.word D) ∈ degreeSpace D m (S.card+g) := by
  rw [high_fill_expand]
  have he (F : (Fin s → D) → Sq (Z × Y)) :
      (∑ i, F i).submatrix (u.word D) (u.word D) =
        ∑ i, (F i).submatrix (u.word D) (u.word D) := by
    ext x y
    simp only [submatrix_apply,Matrix.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => u.degree _ (h i)

end NoncommutingTargetRates
