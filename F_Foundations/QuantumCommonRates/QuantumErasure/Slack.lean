import BlockDiagMemory.Basic

/-! Exact erasure probabilities from upper bounds on failure masses. -/
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Adjoining independent positive diagonal blocks preserves positivity. -/
theorem blockDiagonal_psd {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have ha' : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg A)).isHermitian
  have hb' : (CFC.sqrt B).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg B)).isHermitian
  simpa only [fromBlocks_conjTranspose, ha'.eq, hb'.eq, conjTranspose_zero,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    CFC.sqrt_mul_sqrt_self A ha.nonneg, CFC.sqrt_mul_sqrt_self B hb.nonneg] using
    posSemidef_conjTranspose_mul_self (fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B))

/-- Select a fraction of the unspent mass, including the saturated endpoint. -/
private theorem fraction (r p : ℝ) (hr : r ≤ p) (hp : p ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r + t * (1 - r) = p := by
  rcases (hr.trans hp).eq_or_lt with he | hlt
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have h : 0 < 1 - r := sub_pos.mpr hlt
  refine ⟨(p - r) / (1 - r), div_nonneg (sub_nonneg.mpr hr) h.le,
    (div_le_one h).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ h.ne']
  ring

omit [DecidableEq α] in
/-- Increase a block to a chosen trace without exceeding the source Gram block. -/
private theorem top_up (S L : Matrix α α ℂ) (p : ℝ) (hs : S.trace = 1)
    (hp : p ≤ 1) (hl : (S - L).PosSemidef) (hp' : L.trace.re ≤ p) :
    ∃ U : Matrix α α ℂ, U.PosSemidef ∧ (S - (L + U)).PosSemidef ∧
      (L + U).trace = (p : ℂ) := by
  obtain ⟨t, ht0, ht1, he⟩ := fraction L.trace.re p hp' hp
  have ht0' : (0 : ℂ) ≤ t := by exact_mod_cast ht0
  have ht1' : (0 : ℂ) ≤ 1 - (t : ℂ) := sub_nonneg.mpr (by exact_mod_cast ht1)
  refine ⟨(t : ℂ) • (S - L), hl.smul ht0', ?_, ?_⟩
  · rw [← sub_sub]
    simpa only [sub_smul, one_smul] using hl.smul ht1'
  · have hi := posSemidef_trace_im_zero hl
    rw [trace_sub, hs, Complex.sub_im, Complex.one_im] at hi
    have hli : L.trace.im = 0 := by linarith
    rw [trace_add, trace_smul, smul_eq_mul, trace_sub, hs]
    apply Complex.ext
    · simpa [Complex.mul_re] using he
    · simp [hli]

/-- Convert two upper bounds on failure probabilities into equalities.
Only the diagonal blocks increase. The off-diagonal Gram block stays fixed. -/
theorem fill_slack
    (S : Matrix α α ℂ) (T : Matrix β β ℂ) (C : Matrix α β ℂ)
    (L : Matrix α α ℂ) (R : Matrix β β ℂ) (p q : ℝ)
    (hs : S.trace = 1) (ht : T.trace = 1) (hp : p ≤ 1) (hq : q ≤ 1)
    (hl : (S-L).PosSemidef) (hr : (T-R).PosSemidef)
    (hg : (Matrix.fromBlocks L C Cᴴ R).PosSemidef)
    (hp' : L.trace.re ≤ p) (hq' : R.trace.re ≤ q) :
    ∃ L' : Matrix α α ℂ, ∃ R' : Matrix β β ℂ,
      (S-L').PosSemidef ∧ (T-R').PosSemidef ∧
      (Matrix.fromBlocks L' C Cᴴ R').PosSemidef ∧
      L'.trace = (p:ℂ) ∧ R'.trace = (q:ℂ) := by
  obtain ⟨U, hu, hlu, hpu⟩ := top_up S L p hs hp hl hp'
  obtain ⟨V, hv, hrv, hqv⟩ := top_up T R q ht hq hr hq'
  refine ⟨L + U, R + V, hlu, hrv, ?_, hpu, hqv⟩
  simpa only [fromBlocks_add, add_zero] using hg.add (blockDiagonal_psd hu hv)

end QuantumErasure
