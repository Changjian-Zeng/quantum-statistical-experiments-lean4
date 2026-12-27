import QuantumCommon.Core

/-! Rank cost of a nonvanishing nilpotent chain in an invariant image. -/
namespace QuantumCommon
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E L : Matrix ι ι ℂ} {n : ℕ}

/-- A nilpotent endomorphism cannot be onto a nonzero invariant image. -/
theorem nilpotent_rank_drop (he : IsNilpotent E) (hc : E * L = L * E) (hl : L ≠ 0) :
    (E * L).rank < L.rank := by
  have hle : LinearMap.range (E * L).mulVecLin ≤ LinearMap.range L.mulVecLin := by
    rw [hc]
    rintro _ ⟨x,rfl⟩
    exact ⟨E *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge hle
  intro hge
  have aux (k : ℕ) (x : ι → ℂ) : ∃ y : ι → ℂ, (E ^ k * L) *ᵥ y = L *ᵥ x := by
    induction k generalizing x with
    | zero => exact ⟨x,by rw [pow_zero,Matrix.one_mul]⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := hge (show L *ᵥ x ∈ LinearMap.range L.mulVecLin from ⟨x,rfl⟩)
      obtain ⟨y,hy⟩ := ih z
      rw [mulVecLin_apply] at hz
      refine ⟨y,?_⟩
      rw [pow_succ',Matrix.mul_assoc,← Matrix.mulVec_mulVec,hy,Matrix.mulVec_mulVec,hz]
  obtain ⟨k,hk⟩ := he
  apply hl
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨y,hy⟩ := aux k (Pi.single i 1)
  rw [hk,Matrix.zero_mul,zero_mulVec] at hy
  rw [zero_mulVec,hy]

theorem nilpotent_rank_chain (he : IsNilpotent E) (hc : E * L = L * E)
    (hn : E ^ n * L ≠ 0) : n + 1 ≤ L.rank := by
  induction n generalizing L with
  | zero =>
    rw [pow_zero,Matrix.one_mul] at hn
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (nilpotent_rank_drop he hc hn))
  | succ n ih =>
    have hl : L ≠ 0 := fun h => hn (by rw [h,Matrix.mul_zero])
    rw [pow_succ, Matrix.mul_assoc] at hn
    have hc' : E * (E * L) = E * L * E := by rw [Matrix.mul_assoc E L E, hc]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hc' hn) (nilpotent_rank_drop he hc hl))

end QuantumCommon
