import QuantumCommon.WeightProfile
import QuantumCommon.MemoryFactor

/-! A homogeneous profile forces a rank bound on one common branch.
The branch may mix weight spaces. We only slice its image vector
to apply the profile, then use the full vector in the rank argument. -/
namespace QuantumCommon
open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n k : ℕ} {r R : ℝ}
    {p : ι → ℝ} {Q : Matrix ι ι ℂ}

/-- Slicing after a ratio mask amounts to restricting the input weights. -/
private theorem weight_slice_mem (hp : ∀ i, 0 < p i) (s : ℝ)
    {v : ι → ℂ} (hv : v ∈ LinearMap.range (weightMask p Q R).mulVecLin) :
    (fun i => if p i = s then v i else 0) ∈
      LinearMap.range (weightMask p Q R).mulVecLin := by
  obtain ⟨u,rfl⟩ := hv
  refine ⟨fun j => if R * p j = s then u j else 0, ?_⟩
  funext i
  simp only [mulVecLin_apply, mulVec, dotProduct, weightMask, Matrix.of_apply]
  by_cases hi : p i = s
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p i / p j = R
    · have hj := ((div_eq_iff (hp j).ne').mp h).symm.trans hi
      simp [hj]
    · simp [h]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : p i / p j = R
    · have hj : R * p j ≠ s := fun H => hi (((div_eq_iff (hp j).ne').mp h).trans H)
      simp [hj]
    · simp [h]

/-- The full masked output at the shifted weight depends only on the s layer. -/
private theorem weight_shift_entry (hp : ∀ i, 0 < p i) {a s : ℝ} (ha : 0 < a)
    (v : ι → ℂ) {i : ι} (hi : p i = s / a) :
    (weightMask p Q (1/a) *ᵥ v) i =
      (Q *ᵥ (fun j => if p j = s then v j else 0)) i := by
  simp only [mulVec, dotProduct, weightMask, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : p i / p j = 1 / a ↔ p j = s := by
    rw [div_eq_div_iff (hp j).ne' ha.ne', hi, div_mul_cancel₀ _ ha.ne', one_mul, eq_comm]
  simp only [h, ite_mul, mul_ite, zero_mul, mul_zero]

private theorem weight_shift_zero (hp : ∀ i, 0 < p i) {a s : ℝ} (ha : 0 < a)
    {v : ι → ℂ} (hmin : ∀ j, v j ≠ 0 → s ≤ p j) {i : ι} (hi : p i < s / a) :
    (weightMask p Q (1/a) *ᵥ v) i = 0 := by
  simp only [mulVec, dotProduct, weightMask, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : p i / p j = 1 / a
  · rw [div_eq_div_iff (hp j).ne' ha.ne', one_mul] at h
    have hj : v j = 0 := by
      by_contra hn
      exact (not_le.mpr ((lt_div_iff₀ ha).mp hi)) ((hmin j hn).trans_eq h.symm)
    simp [hj]
  · simp only [h,ite_false,zero_mul]

omit [Fintype ι] in
private theorem weight_triangular {f : Fin (n+1) → ι → ℂ}
    (h : ∀ t, ∃ i, f t i ≠ 0 ∧ ∀ u, u < t → f u i = 0) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc z
  by_contra hz
  let S := Finset.univ.filter (fun t => c t ≠ 0)
  have hS : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  let t := S.max' hS
  have ht : c t ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  obtain ⟨i,hi,he⟩ := h t
  have heq := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heq
  rw [Finset.sum_eq_single t] at heq
  · exact mul_ne_zero ht hi heq
  · intro u hu hne
    by_cases hcu : c u = 0
    · rw [hcu,zero_mul]
    · have hle : u ≤ t := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨hu,hcu⟩)
      rw [he u (lt_of_le_of_ne hle hne),mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- Distinct least weights witness independence even when the vector
at the start has several weight components. -/
theorem weight_mask_independent (hp : ∀ i, 0 < p i) (hr : 1 < r)
    (hprof : weightProfile n r p Q (weightMask p Q R))
    {v : ι → ℂ} (hv : v ∈ LinearMap.range (weightMask p Q R).mulVecLin)
    (hn : v ≠ 0) :
    LinearIndependent ℂ (fun t : Fin (n+1) => weightMask p Q (1/r^t.val) *ᵥ v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let S := Finset.univ.filter (fun j => v j ≠ 0)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hle⟩ := Finset.exists_min_image S p hS
  let s := p a
  have hmin (j : ι) (hj : v j ≠ 0) : s ≤ p j :=
    hle _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  let w := fun i => if p i = s then v i else 0
  have hw : w ≠ 0 := by
    intro h
    apply (Finset.mem_filter.mp ha).2
    simpa [w,s] using congrFun h a
  have hs (j : ι) (hj : w j ≠ 0) : p j = s := by
    by_contra h
    exact hj (by simp [w,h])
  have hpr := hprof w (weight_slice_mem hp s hv) hw s hs
  have hr0 : 0 < r := zero_lt_one.trans hr
  apply weight_triangular
  intro t
  obtain ⟨j,hj,hwj⟩ := hpr t.val (Nat.le_of_lt_succ t.isLt)
  refine ⟨j, ?_, ?_⟩
  · rw [weight_shift_entry hp (pow_pos hr0 _) v hj]
    exact hwj
  · intro u hut
    apply weight_shift_zero hp (pow_pos hr0 _) hmin
    rw [hj]
    exact div_lt_div_of_pos_left (hp a) (pow_pos hr0 _) (pow_lt_pow_right₀ hr hut)

variable [DecidableEq ι]

/-- Unitality selects one branch, and all masks act on its same image. -/
theorem weight_rank (hp : ∀ i, 0 < p i) (hr : 1 < r) (hm : maximalRatio p Q R)
    (hprof : weightProfile n r p Q (weightMask p Q R))
    (L : κ → Matrix ι ι ℂ) (hu : ∑ j, L j * (L j)ᴴ = 1)
    (hk : ∀ j, (L j).rank ≤ k)
    (hc : ∀ j t, L j * weightMask p Q t = weightMask p Q t * L j) :
    n+1 ≤ k := by
  let T := weightMask p Q R
  have ht : T ^ 1 ≠ 0 := by
    obtain ⟨a,b,hn,hab⟩ := hm.1
    rw [pow_one]
    intro hz
    apply hn
    simpa [T,weightMask,hab] using congrArg (fun M => M a b) hz
  obtain ⟨j,hj⟩ := unital_hit L hu ht
  rw [pow_one] at hj
  obtain ⟨a,ha⟩ : ∃ a, (T * L j) *ᵥ Pi.single a 1 ≠ 0 := by
    by_contra! hz
    apply hj
    exact Matrix.ext_of_mulVec_single fun i => by rw [hz,zero_mulVec]
  let v := (T * L j) *ᵥ Pi.single a 1
  have hv : v ∈ LinearMap.range T.mulVecLin := ⟨L j *ᵥ Pi.single a 1, mulVec_mulVec _ _ _⟩
  have hi := weight_mask_independent hp hr hprof hv ha
  have hmj (t : ℝ) : weightMask p Q t *ᵥ v ∈ LinearMap.range (L j).mulVecLin := by
    refine ⟨weightMask p Q t *ᵥ (T *ᵥ Pi.single a 1), ?_⟩
    have hT : L j * T = T * L j := hc j R
    rw [mulVecLin_apply, mulVec_mulVec _ (L j), hc j t, ← mulVec_mulVec,
      mulVec_mulVec _ (L j), hT]
  let f : Fin (n+1) → LinearMap.range (L j).mulVecLin :=
    fun t => ⟨_,hmj (1/r^t.val)⟩
  have hf : LinearIndependent ℂ f :=
    LinearIndependent.of_comp (LinearMap.range (L j).mulVecLin).subtype hi
  have hdim := hf.fintype_card_le_finrank
  rw [Fintype.card_fin] at hdim
  exact hdim.trans (hk j)

end QuantumCommon
