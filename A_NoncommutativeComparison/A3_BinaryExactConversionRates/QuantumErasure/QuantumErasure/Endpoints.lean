import QuantumErasure.Bounds

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- Total erasure is always achievable. -/
theorem all_erased {X Y : Matrix ι ι ℂ} (hx : IsQuantumState X) (hy : IsQuantumState Y) :
    Converts X Y 1 1 := by
  unfold Converts
  rw [readout_iff]
  refine ⟨![0,1,0], ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact PosSemidef.zero
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · simp [Fin.sum_univ_three]
  · intro k
    fin_cases k <;> simp [hx.2]
  · intro k
    fin_cases k <;> simp [hy.2]

/-- No input information means that the two target records must coincide. -/
theorem identical_iff {X : Matrix ι ι ℂ} (hx : IsQuantumState X) (p q : ℝ) (m : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ToCopies X X p q m ↔ p^m = 1 ∧ q^m = 1 := by
  rw [copies_iff _ _ _ _ _ hp hp' hq hq']
  constructor
  · rintro ⟨Φ, h0, h1⟩
    have h := h0.symm.trans h1
    have u := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => (A 0 0).re) h
    have v := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => (A 2 2).re) h
    simp [-Complex.ofReal_pow] at u v
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e,f⟩
    rw [e,f]
    exact all_erased hx hx

theorem zero_copies {X Y : Matrix ι ι ℂ} (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ToCopies X Y p q 0 := by
  rw [copies_iff _ _ _ _ _ hp hp' hq hq', pow_zero, pow_zero]
  exact all_erased hx hy

/-- Orthogonal preparations produce any number of output copies from a single input. -/
theorem orthogonal_unbounded (A : Matrix ι α ℂ) (B : Matrix ι β ℂ)
    (ha : (A * Aᴴ).trace = 1) (hb : (B * Bᴴ).trace = 1) (hz : Aᴴ * B = 0)
    (p q : ℝ) (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ToCopies (A * Aᴴ) (B * Bᴴ) p q m := by
  rw [copies_iff _ _ _ _ _ hp hp' hq hq',
      gram_iff _ _ _ _ ha hb (pow_le_one₀ hp hp') (pow_le_one₀ hq hq')]
  refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_zero]
    exact posSemidef_conjTranspose_mul_self A
  · rw [sub_zero]
    exact posSemidef_conjTranspose_mul_self B
  · rw [hz, conjTranspose_zero]
    exact blockDiagonal_psd PosSemidef.zero PosSemidef.zero
  · simpa using pow_nonneg hp m
  · simpa using pow_nonneg hq m

end QuantumErasure
