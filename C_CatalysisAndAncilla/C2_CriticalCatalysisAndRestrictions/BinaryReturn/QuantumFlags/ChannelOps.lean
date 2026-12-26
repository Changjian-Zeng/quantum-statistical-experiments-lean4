import QuantumFlags.CommonChannel

/-! Composition, adjoining an unchanged register, and change of coordinates
for a single channel acting on two states. -/
namespace QuantumFlags
open Matrix
open scoped Kronecker
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem channel_comp [DecidableEq O] {A B : Matrix J J ℂ}
    (h : CommonChannel X Y U V) (k : CommonChannel U V A B) :
    CommonChannel X Y A B := by
  obtain ⟨R, _, K, hp, hu, hv⟩ := h
  obtain ⟨S, _, L, hq, ha, hb⟩ := k
  have act (Z : Matrix I I ℂ) :
      (∑ z : S × R, L z.1 * K z.2 * Z * (L z.1 * K z.2)ᴴ) =
      ∑ s, L s * (∑ r, K r * Z * (K r)ᴴ) * (L s)ᴴ := by
    simp only [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨S × R, inferInstance, fun z => L z.1 * K z.2, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_comm, ← hp]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      _ = (K r)ᴴ * (∑ s, (L s)ᴴ * L s) * K r := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hq, Matrix.mul_one]
  · rw [act, hu, ha]
  · rw [act, hv, hb]

private theorem keep_sum {D F R : Type} [Fintype R] (A : R → Matrix D D ℂ)
    (C : Matrix F F ℂ) : (∑ r, A r ⊗ₖ C) = (∑ r, A r) ⊗ₖ C := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

theorem channel_keep [DecidableEq J] (h : CommonChannel X Y U V)
    (A B : Matrix J J ℂ) :
    CommonChannel (X ⊗ₖ A) (Y ⊗ₖ B) (U ⊗ₖ A) (V ⊗ₖ B) := by
  obtain ⟨R, _, K, hp, hu, hv⟩ := h
  refine ⟨R, inferInstance, fun r => K r ⊗ₖ (1 : Matrix J J ℂ), ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, keep_sum, hp, Matrix.one_kronecker_one]
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, keep_sum, hu]
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, keep_sum, hv]

theorem channel_reindex [DecidableEq O] (e : I ≃ O)
    (hx : ∀ i j, X i j = U (e i) (e j)) (hy : ∀ i j, Y i j = V (e i) (e j)) :
    CommonChannel X Y U V := by
  let K := Matrix.of fun o i => if o = e i then (1 : ℂ) else 0
  have act (Z : Matrix I I ℂ) (W : Matrix O O ℂ)
      (hz : ∀ i j, Z i j = W (e i) (e j)) : K * Z * Kᴴ = W := by
    ext o p
    obtain ⟨i,rfl⟩ := e.surjective o
    obtain ⟨j,rfl⟩ := e.surjective p
    simp [Matrix.mul_apply, K, apply_ite star, ite_mul, mul_ite, hz]
  refine ⟨Unit, inferInstance, fun _ => K, ?_, ?_, ?_⟩
  · ext i j
    simp [Matrix.mul_apply, K, Matrix.one_apply, apply_ite star, mul_ite, eq_comm]
  · simpa using act X U hx
  · simpa using act Y V hy

end QuantumFlags
