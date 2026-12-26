import QuantumCommon.SpinSlice

namespace QuantumCommon

open Matrix BlockDiagMemory

private theorem spin_pack {I G H : Type} [Fintype I] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (T : I → Matrix H G ℂ)
    (hr : ∀ i, (T i).rank ≤ k) (hf : ∑ i, (T i)ᴴ * T i = 1) :
    ∃ K : CPTPMap G H, (∀ j, (K.kraus j).rank ≤ k) ∧
      ∀ D, K.apply D = ∑ i, T i * D * (T i)ᴴ := by
  let e := (Fintype.equivFin I).symm
  have he : ∑ j, (T (e j))ᴴ * T (e j) = 1 :=
    (e.sum_comp (fun i => (T i)ᴴ * T i)).trans hf
  refine ⟨{krausLen := Fintype.card I, kraus := T ∘ e, trace_preserving := he},
    fun j => hr (e j), fun D => ?_⟩
  exact e.sum_comp (fun i => T i * D * (T i)ᴴ)

theorem spin_assemble {n m r k : ℕ}
    (L : ∀ b : Fin (n/2+1), ∀ t : Fin (m/2+1), Fin r →
      Matrix (Fin (m-2*t.val+1)) (Fin (n-2*b.val+1)) ℂ)
    (hr : ∀ b t j, (L b t j).rank ≤ k)
    (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1) :
    ∃ K : CPTPMap (spinSpace n) (spinSpace m),
      (∀ j, (K.kraus j).rank ≤ k) ∧
      ∀ D : ∀ b : Fin (n/2+1), Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ,
        K.apply (blockDiagonal' D) =
          blockDiagonal' fun t => ∑ b, ∑ j, L b t j * D b * (L b t j)ᴴ := by
  let T (i : Fin (n/2+1) × Fin (m/2+1) × Fin r) :=
    spinSeat m i.2.1 * L i.1 i.2.1 i.2.2 * (spinSeat n i.1)ᴴ
  have h₁ (i) : (T i).rank ≤ k :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (hr i.1 i.2.1 i.2.2))
  have h₂ : ∑ i, (T i)ᴴ * T i = 1 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (spin_seat_full n)
    calc
      _ = spinSeat n b * (∑ t, ∑ j, (L b t j)ᴴ * L b t j) * (spinSeat n b)ᴴ := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro j _
        simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (spinSeat m t)ᴴ, spin_seat_unit, Matrix.one_mul]
      _ = _ := by rw [hf, Matrix.mul_one]
  obtain ⟨K,hk,he⟩ := spin_pack T h₁ h₂
  refine ⟨K,hk,fun D => ?_⟩
  rw [he, ← spin_seat_blocks m, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockDiagonal' D), spin_seat_action, Matrix.mul_assoc,
    ← Matrix.mul_assoc (spinSeat n b)ᴴ, spin_seat_unit, Matrix.one_mul]

end QuantumCommon
