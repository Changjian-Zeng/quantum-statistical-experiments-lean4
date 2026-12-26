import QuantumCommon.CornerFamily
import QuantumCommon.MemoryFactor

/-! Lift a low-rank decomposition of the identity on a common support
to the ambient space. The orthogonal complement uses rank-one terms. -/
namespace QuantumCommon
open Matrix

variable {σ : Type} {N m r k : ℕ}

theorem corner_fill (X : σ → Matrix (Fin N) (Fin N) ℂ)
    (Y : σ → Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin N) (Fin m) ℂ)
    (hv : Vᴴ * V = 1) (hx : ∀ i, X i = V * Y i * Vᴴ)
    (K : Fin r → Matrix (Fin m) (Fin m) ℂ)
    (hc : ∀ j, K j ∈ rowComm Y) (hr : ∀ j, (K j).rank ≤ k)
    (hu : ∑ j, K j = 1) (hk : 1 ≤ k) :
    ∃ t, ∃ L : Fin t → Matrix (Fin N) (Fin N) ℂ,
      (∀ j, L j ∈ rowComm X) ∧ (∀ j, (L j).rank ≤ k) ∧
      (∑ j, L j = 1) ∧ ∀ x : Fin N → ℂ, x ≠ 0 → ∃ j, L j *ᵥ x ≠ 0 := by
  let C := 1 - V * Vᴴ
  have hl : C * V = 0 := by
    unfold C
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hv, Matrix.mul_one, sub_self]
  have hd : Vᴴ * C = 0 := by
    unfold C
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hv, Matrix.one_mul, sub_self]
  have hcc : C * C = C := by
    change C * (1 - V * Vᴴ) = C
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hl, Matrix.zero_mul, sub_zero]
  let F : Fin r ⊕ Fin N → Matrix (Fin N) (Fin N) ℂ :=
    Sum.elim (fun j => V * K j * Vᴴ) (fun i => C * single i i 1 * C)
  have hcomm : ∀ j, F j ∈ rowComm X := by
    rintro (j|i) a
    · change V * K j * Vᴴ * X a = X a * (V * K j * Vᴴ)
      rw [hx]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
      rw [← Matrix.mul_assoc (K j), hc j a, Matrix.mul_assoc]
    · have h1 : C * X a = 0 := by
        rw [hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.zero_mul, Matrix.zero_mul]
      have h2 : X a * C = 0 := by
        rw [hx, Matrix.mul_assoc, hd, Matrix.mul_zero]
      change C * single i i 1 * C * X a = X a * (C * single i i 1 * C)
      rw [Matrix.mul_assoc _ C, h1, Matrix.mul_zero, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]
  have hbound : ∀ j, (F j).rank ≤ k := by
    rintro (j|i)
    · exact (memory_factor_rank V (K j) Vᴴ).trans (hr j)
    · apply (memory_factor_rank C (single i i (1 : ℂ)) C).trans
      apply le_trans _ hk
      have he : single i i (1 : ℂ) = single i () (1 : ℂ) * single () i (1 : ℂ) := by simp
      rw [he]
      exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (single i () (1 : ℂ)))
  have hsum : ∑ j, F j = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [F, Sum.elim_inl, Sum.elim_inr, ← Matrix.sum_mul, ← Matrix.mul_sum,
      hu, Matrix.sum_single_one, Matrix.mul_one, hcc]
    exact add_sub_cancel _ _
  let e := (Fintype.equivFin (Fin r ⊕ Fin N)).symm
  have hs : ∑ j, F (e j) = 1 := (e.sum_comp F).trans hsum
  refine ⟨Fintype.card (Fin r ⊕ Fin N), fun j => F (e j), fun j => hcomm (e j), fun j => hbound (e j), hs, ?_⟩
  intro x hx'
  by_contra! hz
  apply hx'
  rw [← Matrix.one_mulVec x, ← hs, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun j _ => hz j

end QuantumCommon
