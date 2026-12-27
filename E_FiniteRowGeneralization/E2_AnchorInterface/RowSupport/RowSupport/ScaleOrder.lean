import QuantumCommon.OrderDomain

/-! Cancellation of a common scale on two ordered auxiliary supports. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder

variable {H : Type} [Fintype H] {K L : Sq H}

/-- The least scalar dominating one state by another is attained. -/
theorem row_least_scale (hk : IsQuantumState K) (hl : IsQuantumState L) (h : supportedIn K L) :
    ∃ r : ℝ, 0 < r ∧ (r • L - K).PosSemidef ∧
      ∀ s : ℝ, 0 ≤ s → (s • L - K).PosSemidef → r ≤ s := by
  let S := {s : ℝ | (s • L - K).PosSemidef}
  have ne : S.Nonempty := by
    obtain ⟨t,ht⟩ := h
    have he : (Real.exp t) • L = tiltRow L t := by
      ext i j : 1
      simp only [tiltRow, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    exact ⟨Real.exp t, show (Real.exp t • L - K).PosSemidef by rwa [he]⟩
  have bound (s : ℝ) (hs : s ∈ S) : 1 ≤ s := by
    change (s • L - K).PosSemidef at hs
    have ht := (Complex.nonneg_iff.mp hs.trace_nonneg).1
    simpa [Matrix.trace_sub, Matrix.trace_smul, hl.2, hk.2, Complex.real_smul, sub_nonneg] using ht
  have bb : BddBelow S := ⟨1, fun s hs => bound s hs⟩
  have closed : IsClosed S := by
    unfold S
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_le continuous_const
      ((continuous_id.smul (continuous_const (y := L))).sub (continuous_const (y := K)))
  have hit : sInf S ∈ S := closed.csInf_mem ne bb
  exact ⟨sInf S, lt_of_lt_of_le zero_lt_one (bound _ hit), hit, fun _ _ hs => csInf_le bb hs⟩

/-- A common order factor cancels, even for a singular auxiliary pair. -/
theorem row_scale_cancel {a b : ℝ} (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : supportedIn K L) (hb : 0 ≤ b)
    (g : ∀ r : ℝ, 0 < r → (r • L - K).PosSemidef → ((r * b) • L - a • K).PosSemidef) :
    a ≤ b := by
  by_contra! hlt
  have ha : 0 < a := hb.trans_lt hlt
  obtain ⟨r,hr,hp,hm⟩ := row_least_scale hk hl h
  have he := (g r hr hp).smul (inv_pos.mpr ha).le
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at he
  have hu := hm _ (by positivity) he
  rw [← div_eq_inv_mul, le_div_iff₀ ha] at hu
  exact (mul_lt_mul_of_pos_left hlt hr).not_ge hu

end QuantumCommon
