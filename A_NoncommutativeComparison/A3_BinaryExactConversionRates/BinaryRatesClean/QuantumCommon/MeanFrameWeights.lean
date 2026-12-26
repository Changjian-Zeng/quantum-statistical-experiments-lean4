import QuantumCommon.MeanFrameRigid

/-! A matched coordinate map transmits arbitrary functions of the
likelihood ratio with their reference weight. Both orientations are
needed when one of the two reference weights can vanish. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : I → Sq J} {a b : I → ℝ} {c d : J → ℝ}

def frameSlice (a b : I → ℝ) (r t : ℝ) : I → ℝ :=
  fun i => if a i * t = b i * r then a i else 0

omit [DecidableEq I] in
theorem frameMix_null (hp : ∀ i, (P i).PosSemidef) (ha : ∀ i, 0 ≤ a i)
    (h : frameMix P a = realDiag c) (i : I) (j : J) (hi : a i ≠ 0) (hj : c j = 0) :
    ∀ k, P i j k = 0 ∧ P i k j = 0 := by
  apply framePost_null (hp i) j
  have e := (frameMix_diag h j).trans hj
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (ha k)
    (Complex.nonneg_iff.mp ((hp k).diag_nonneg (i:=j))).1)).mp e i (Finset.mem_univ i)
  exact (mul_eq_zero.mp z).resolve_left hi

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
theorem frameMatched_swap (h : frameMatched P a b c d) : frameMatched P b a d c := by
  intro i j hij
  exact h i j (Ne.symm hij)

omit [DecidableEq I] in
theorem frameMix_weight (hp : ∀ i, (P i).PosSemidef) (ha : ∀ i, 0 ≤ a i)
    (h : frameMix P a = realDiag c) (hm : frameMatched P a b c d) (g : ℝ → ℝ) :
    frameMix P (fun i => a i * g (b i / a i)) =
      realDiag (fun j => c j * g (d j / c j)) := by
  ext j k
  have e := congrArg (fun Z : Sq J => Z j k) h
  simp only [frameMix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at e ⊢
  calc
    _ = (g (d j / c j) : ℂ) * ∑ i, (a i : ℂ) * P i j k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      by_cases hj : c j = 0
      · simp [(frameMix_null hp ha h i j hi hj k).1]
      by_cases he : a i * d j = b i * c j
      · have he' : b i / a i = d j / c j := (div_eq_div_iff hi hj).mpr
          (he.symm.trans (mul_comm _ _))
        rw [he',Complex.ofReal_mul]
        ring
      · simp [(hm i j he k).1]
    _ = _ := by
      rw [e]
      by_cases he : j = k
      · subst k
        simp [realDiag,mul_comm]
      · simp [realDiag,diagonal_apply_ne _ he]

omit [Fintype I] [DecidableEq I] in
theorem frameSlice_weight (a b : I → ℝ) (r t : ℝ) :
    frameSlice a b r t = fun i => a i * (if t = (b i / a i)*r then 1 else 0) := by
  funext i
  by_cases h : a i = 0
  · simp [frameSlice,h]
  have he : a i * t = b i * r ↔ t = (b i / a i)*r := by
    rw [div_mul_eq_mul_div,eq_div_iff h,mul_comm t]
  simp [frameSlice,he]

omit [DecidableEq I] in
theorem frameMix_slice (hp : ∀ i, (P i).PosSemidef) (ha : ∀ i, 0 ≤ a i)
    (h : frameMix P a = realDiag c) (hm : frameMatched P a b c d) (r t : ℝ) :
    frameMix P (frameSlice a b r t) = realDiag (frameSlice c d r t) := by
  rw [frameSlice_weight,frameSlice_weight]
  exact frameMix_weight hp ha h hm (fun z => if t = z*r then 1 else 0)

omit [DecidableEq I] in
theorem frameMix_slice_matched (hp : ∀ i, (P i).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
      frameMix P (frameSlice a b r t) = realDiag (frameSlice c d r t) ∧
      frameMix P (frameSlice b a t r) = realDiag (frameSlice d c t r)) :
    frameMatched P a b c d := by
  intro i j hij
  obtain ⟨h₁,h₂⟩ := hs (a i) (b i) (ha i) (hb i)
  have he : c j * b i ≠ d j * a i := by rw [mul_comm,mul_comm (d j)]; exact Ne.symm hij
  by_cases hi : a i = 0
  · have hb' : b i ≠ 0 := by intro h; simp [hi,h] at hij
    apply frameMix_null hp _ h₂ i j
    · simp [frameSlice,mul_comm,hb']
    · simp [frameSlice,Ne.symm he]
    · intro k
      exact ite_nonneg (hb k) le_rfl
  · apply frameMix_null hp _ h₁ i j
    · simp [frameSlice,mul_comm,hi]
    · simp [frameSlice,he]
    · intro k
      exact ite_nonneg (ha k) le_rfl

omit [Fintype I] [DecidableEq I] in
theorem frame_edge_weight (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℝ) :
    (fun i => edgeSeg (a i) (b i) s) =
      fun i => a i * (if 0 < b i / a i then exp (s * log (b i/a i)) else 0) := by
  funext i
  rcases (ha i).eq_or_lt with h|h
  · simp [edgeSeg,← h]
  simp [edgeSeg,h,div_pos_iff_of_pos_right h]

omit [DecidableEq I] in
theorem frameMix_edge (hp : ∀ i, (P i).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ j, 0 ≤ c j)
    (h : frameMix P a = realDiag c) (hm : frameMatched P a b c d) (s : ℝ) :
    frameMix P (fun i => edgeSeg (a i) (b i) s) =
      realDiag (fun j => edgeSeg (c j) (d j) s) := by
  rw [frame_edge_weight a b ha,frame_edge_weight c d hc]
  exact frameMix_weight hp ha h hm (fun z => if 0 < z then exp (s * log z) else 0)

end QuantumCommon
