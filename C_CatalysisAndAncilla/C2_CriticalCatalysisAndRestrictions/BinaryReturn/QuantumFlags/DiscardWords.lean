import QuantumFlags.WordChannels

/-! The channel that drops a suffix of a product word. The two discarded
states may differ, provided that each has unit trace. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped Kronecker

variable {I J : Type}

/-- Read and discard the second register in its standard basis. -/
theorem channel_discard [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (X Y : Matrix I I ℂ) {A B : Matrix J J ℂ} (ha : A.trace = 1) (hb : B.trace = 1) :
    CommonChannel (X ⊗ₖ A) (Y ⊗ₖ B) X Y := by
  let K : J → Matrix I (I × J) ℂ := fun j => Matrix.of fun i x =>
    if i = x.1 then (if j = x.2 then 1 else 0) else 0
  have act (Z : Matrix I I ℂ) (W : Matrix J J ℂ) (hw : W.trace = 1) :
      ∑ j, K j * (Z ⊗ₖ W) * (K j)ᴴ = Z := by
    ext i k
    simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, K,
      apply_ite star, mul_ite, ite_mul]
    change ∑ j, Z i k * W j j = Z i k
    rw [← Finset.mul_sum, show ∑ j, W j j = 1 from hw, mul_one]
  refine ⟨J, inferInstance, K, ?_, act X A ha, act Y B hb⟩
  ext ⟨i,u⟩ ⟨k,v⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, K, Matrix.one_apply, apply_ite star,
    mul_ite, ite_and]
  simp [eq_comm]

theorem word_trace [Fintype I] (n : ℕ) {X : Matrix I I ℂ} (hx : X.trace = 1) :
    (wordMatrix n X).trace = 1 := by
  change (∑ x : Fin n → I, ∏ t, X (x t) (x t)) = 1
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i => X i i)]
  simp [show ∑ i, X i i = 1 from hx]

private def cutWord (n m : ℕ) (I : Type) :
    (Fin (n + m) → I) ≃ ((Fin n → I) × (Fin m → I)) :=
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  { toFun := fun x => (fun i => x (e (.inl i)), fun i => x (e (.inr i)))
    invFun := fun y i => Sum.elim y.1 y.2 (e.symm i)
    left_inv := by
      intro x
      funext i
      obtain ⟨t,rfl⟩ := e.surjective i
      cases t <;> simp
    right_inv := by
      rintro ⟨x,y⟩
      simp }

private theorem cut_entry (n m : ℕ) (X : Matrix I I ℂ) (x y : Fin (n + m) → I) :
    wordMatrix (n + m) X x y =
      (wordMatrix n X ⊗ₖ wordMatrix m X) (cutWord n m I x) (cutWord n m I y) := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  change (∏ t, X (x t) (y t)) = _
  rw [← e.prod_comp (fun t => X (x t) (y t)), Fintype.prod_sum_type]
  rfl

theorem drop_suffix [Fintype I] [DecidableEq I] {X Y : Matrix I I ℂ}
    (hx : X.trace = 1) (hy : Y.trace = 1) (n m : ℕ) (le : m ≤ n) :
    CommonChannel (wordMatrix n X) (wordMatrix n Y) (wordMatrix m X) (wordMatrix m Y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact channel_comp (channel_reindex (cutWord m k I) (cut_entry m k X) (cut_entry m k Y))
    (channel_discard _ _ (word_trace k hx) (word_trace k hy))

end QuantumFlags
