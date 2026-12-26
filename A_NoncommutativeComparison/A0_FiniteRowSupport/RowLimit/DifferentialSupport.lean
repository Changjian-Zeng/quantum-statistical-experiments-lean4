import DifferentialInterior

noncomputable section
namespace RowDifferential
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real RowMask RowTransform
open PositiveCharacters (Strict)
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {i : T} {D : RowCompare.System X → ℝ}


theorem Law.cut_zero (h : Law i D) (v : Letter X) : entry D (cut v) = 0 := by
  have e := h.entry_mul (cut v) (cut v)
  rw [cut_idem] at e
  by_cases hi : v.x i = 0
  · have t : (cut v).x i = 0 := by simp [cut,hi]
    rw [t,zero_mul,add_zero] at e
    exact e
  have t : (cut v).x i = 1 := by simp [cut,hi]
  rw [t,one_mul] at e
  linarith

theorem Law.probe_zero (h : Law i D) {v : Letter X} (hi : v.x i ≠ 0) :
    entry D (probe v) = 0 := by
  have e : cut v * probe v = cut v * (1+1) := by
    ext j
    by_cases hj : v.x j = 0 <;> simp [cut,probe,hj]
  have t := congrArg (entry D) e
  have on : (cut v).x i = 1 := by simp [cut,hi]
  have two : entry D (1+1) = 0 :=
    h.constant (1+1) (add_pos zero_lt_one zero_lt_one) _ (fun _ => rfl)
  rw [h.entry_mul,h.entry_mul,h.cut_zero,on,one_mul,one_mul,two,mul_zero,mul_zero,
    add_zero,add_zero] at t
  exact t

variable [Fintype T]

theorem Law.sparse (h : Law i D) :
    ∃ a : T → ℝ, (∀ j, 0 ≤ a j) ∧ a i = 0 ∧ ∀ v : Letter X,
      entry D v = v.x i * ∑ j, a j * (log (v.x i) - log (v.x j)) := by
  obtain ⟨a,p,z,e⟩ := h.full
  refine ⟨a,p,z,fun v => ?_⟩
  have k := h.entry_mul (cut v) (fill v)
  rw [cut_fill,h.cut_zero,mul_zero,add_zero,e _ (fill_strict v)] at k
  rw [k,← mul_assoc,← Letter.mul,cut_fill]
  simp only [fill_log]

def Formula (i : T) (D : RowCompare.System X → ℝ) (q : ℝ) (w : Weights T) : Prop :=
  ∀ v : Letter X, entry D v = q * (v.x i * (log (v.x i) - meanLog w v.x))

theorem Law.normalized (h : Law i D) (hx : shared X)
    (u : D (lift X X (domain_origin hx)) = 1) :
    ∃ (q : ℝ) (w : Weights T), 0 < q ∧ w.w i = 0 ∧ Formula i D q w := by
  obtain ⟨a,p,z,e⟩ := h.sparse
  let q := ∑ j, a j
  have hq : 0 < q := by
    have nn : 0 ≤ q := Finset.sum_nonneg fun j _ => p j
    rcases nn.eq_or_lt with he|he
    · have zero (j : T) : a j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p j)).mp he.symm j (Finset.mem_univ j)
      have b := h.total (embed X (domain_origin hx))
      simp only [e,zero,zero_mul,Finset.sum_const_zero,mul_zero] at b
      exact False.elim (one_ne_zero (u.symm.trans b))
    exact he
  let w : Weights T := ⟨fun j => a j/q,fun j => div_nonneg (p j) hq.le,by
    rw [← Finset.sum_div]; exact div_self hq.ne'⟩
  refine ⟨q,w,hq,by simp [w,z],fun v => ?_⟩
  have r : q * meanLog w v.x = ∑ j, a j * log (v.x j) := by
    unfold meanLog
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change q * (a j / q * log (v.x j)) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hq.ne']
  rw [e]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [← r]
  unfold q
  ring

end RowDifferential
