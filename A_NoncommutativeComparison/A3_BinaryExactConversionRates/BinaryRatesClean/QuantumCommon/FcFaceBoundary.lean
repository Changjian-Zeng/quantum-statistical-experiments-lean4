import QuantumCommon.FcFace

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}
  {r : Fin 2 → ℝ} {i j : Fin 2} {p : ℝ}

/-- The weak row of a face contains the anchor range, even without
    a separate normalization hypothesis on either row. -/
theorem fcFace_range (u : WinFace X) :
    LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin := by
  obtain ⟨R,hR⟩ := binFlagProj_factor (X 0)
  rw [altFrame_support u] at hR
  have h : X 0 * (R * X 1) = X 1 := by
    rw [← Matrix.mul_assoc, ← hR, u.fixed]
  rintro _ ⟨v,rfl⟩
  refine ⟨(R * X 1) *ᵥ v, ?_⟩
  change X 0 *ᵥ (R * X 1) *ᵥ v = X 1 *ᵥ v
  rw [Matrix.mulVec_mulVec, h]

omit [DecidableEq I] in
theorem fcRows_range_forces (hij : i ≠ j)
    (h : LinearMap.range (fcRows X r i).mulVecLin ≤
      LinearMap.range (fcRows X r j).mulVecLin) : r i = 1 := by
  obtain ⟨R,hR⟩ := winFace_factor h
  have he := congrArg (fun M => M (Sum.inr i) (Sum.inr i)) hR
  simp [fcRows, Matrix.mul_apply, Fintype.sum_sum_type, hij.symm] at he
  exact_mod_cast (sub_eq_zero.mp he).symm

omit [DecidableEq I] in
/-- Private flags separate the two ranges. The smaller row cannot
    have its own flag, and the larger row must retain its input. -/
theorem fcRows_range_iff (hij : i ≠ j) (hx : X i ≠ 0) :
    LinearMap.range (fcRows X r i).mulVecLin ≤ LinearMap.range (fcRows X r j).mulVecLin ↔
      r i = 1 ∧ r j ≠ 0 ∧ LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin := by
  constructor
  · intro h
    have hi := fcRows_range_forces hij h
    obtain ⟨R,hR⟩ := winFace_factor h
    have he : X i = X j * ((r j : ℂ) • R.submatrix Sum.inl Sum.inl) := by
      ext a b : 1
      have hm := congrArg (fun M => M (Sum.inl a) (Sum.inl b)) hR
      rw [Matrix.mul_smul]
      simpa [fcRows, hi, Matrix.mul_apply, Fintype.sum_sum_type, Finset.mul_sum,
        mul_assoc] using hm
    refine ⟨hi,fun hz => hx ?_,?_⟩
    · simpa [hz] using he
    · rw [he]
      rintro _ ⟨v,rfl⟩
      exact ⟨_,Matrix.mulVec_mulVec _ _ _⟩
  · rintro ⟨hi,hj,hs⟩
    obtain ⟨R,hR⟩ := winFace_factor hs
    have hn : (r j : ℂ) ≠ 0 := by exact_mod_cast hj
    have he : fcRows X r i =
        fcRows X r j * blk (((r j : ℂ)⁻¹) • R) (0 : Sq (Fin 2)) := by
      simp only [fcRows,hi,hR,blk,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,
        inv_smul_smul₀ hn]
      simp
    rw [he]
    rintro _ ⟨v,rfl⟩
    exact ⟨_,Matrix.mulVec_mulVec _ _ _⟩

omit [DecidableEq I] in
theorem fcRows_range_strict (hp : p ≠ 1)
    (h : LinearMap.range (fcRows X ![p,1] 1).mulVecLin ≤
      LinearMap.range (fcRows X ![p,1] 0).mulVecLin) :
    LinearMap.range (fcRows X ![p,1] 1).mulVecLin <
      LinearMap.range (fcRows X ![p,1] 0).mulVecLin := by
  exact lt_of_le_not_ge h fun ht =>
    hp (fcRows_range_forces (show (0 : Fin 2) ≠ 1 by decide) ht)

theorem fcFace_strict (u : WinFace X) (hp : 0 < p) (ht : p < 1) :
    LinearMap.range (fcRows X ![p,1] 1).mulVecLin <
      LinearMap.range (fcRows X ![p,1] 0).mulVecLin :=
  fcRows_range_strict ht.ne (fcFace_range (fcFace u hp ht.le))

/-- The assumptions concern only the weak retention. The anchor retention
    is forced by existence of the face. -/
theorem fcRows_face_iff (hx : ∀ k, IsQuantumState (X k))
    (hp : 0 ≤ r 0) (ht : r 0 ≤ 1) :
    Nonempty (WinFace (fcRows X r)) ↔
      r 1 = 1 ∧ 0 < r 0 ∧ Nonempty (WinFace X) := by
  constructor
  · rintro ⟨u⟩
    have hn : X 1 ≠ 0 := fun h => by
      have e := (hx 1).2
      rw [h, trace_zero] at e
      exact zero_ne_one e
    obtain ⟨ha,hw,hs⟩ := (fcRows_range_iff (by decide : (1 : Fin 2) ≠ 0) hn).mp
      (fcFace_range u)
    exact ⟨ha,lt_of_le_of_ne hp hw.symm,winFace_exists hx hs⟩
  · rintro ⟨ha,hw,⟨u⟩⟩
    have he : r = ![r 0,1] := by
      funext k
      fin_cases k
      · rfl
      · exact ha
    rw [he]
    exact ⟨fcFace u hw ht⟩

omit [DecidableEq I] in
/-- At full retention both ranges are merely padded by zeros. -/
theorem fcRows_range_one (hx : ∀ k, X k ≠ 0) :
    LinearMap.range (fcRows X ![1,1] 1).mulVecLin <
      LinearMap.range (fcRows X ![1,1] 0).mulVecLin ↔
    LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    fcRows_range_iff (by decide : (1 : Fin 2) ≠ 0) (hx 1),
    fcRows_range_iff (by decide : (0 : Fin 2) ≠ 1) (hx 0)]
  simp

omit [DecidableEq I] in
theorem fcFace_rows_ne (u : WinFace X) (k : Fin 2) : X k ≠ 0 := by
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
  · intro h
    exact u.weakPos.isUnit.ne_zero (by rw [h, Matrix.mul_zero, Matrix.zero_mul])
  · intro h
    exact u.corePos.isUnit.ne_zero (by simp [h])

/-- Strictness is created by any positive private mass or inherited
    from the original pair at full retention. -/
theorem fcFace_strict_iff (u : WinFace X) (hp : 0 < p) (ht : p ≤ 1) :
    LinearMap.range (fcRows X ![p,1] 1).mulVecLin <
      LinearMap.range (fcRows X ![p,1] 0).mulVecLin ↔
      p < 1 ∨ LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin := by
  rcases ht.eq_or_lt with rfl | h
  · simpa only [lt_self_iff_false,false_or] using fcRows_range_one (fcFace_rows_ne u)
  · exact iff_of_true (fcFace_strict u hp h) (Or.inl h)

end QuantumCommon
