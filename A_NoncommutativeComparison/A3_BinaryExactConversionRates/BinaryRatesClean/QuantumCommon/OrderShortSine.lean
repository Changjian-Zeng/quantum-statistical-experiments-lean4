import QuantumCommon.OrderShortSinePath

/-! Tilt the positive sine mode by reciprocal geometric weights. A
single split works for the two normalized probability vectors. -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 1500000

private theorem short_normalize_pos {D : ℕ} (hd : 2 ≤ D)
    (p : Fin D → ℝ) (hp : ∀ i, 0 < p i) :
    (∀ i, 0 < p i / ∑ j, p j) ∧ ∑ i, p i / (∑ j, p j) = 1 := by
  have he : Finset.univ.Nonempty (α := Fin D) := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have h := Finset.sum_pos (fun i _ => hp i) he
  exact ⟨fun i => div_pos (hp i) h,by rw [← Finset.sum_div,div_self h.ne']⟩

theorem short_sine_eq {D : ℕ} (hd : 2 ≤ D) :
    let x := 4/5*cos (π/((D:ℝ)+1))
    x ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ p q t : Fin D → ℝ,
      (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, i.val=0 → t i=0) ∧
      (∀ i, i.val+1=D → t i=1) ∧
      ∀ i j : Fin D, i.val+1=j.val →
        x*p j*t j = (1/5)*p i ∧ x*q j*t j = (4/5)*q i ∧
        x*p i*(1-t i) = (4/5)*p j ∧ x*q i*(1-t i) = (1/5)*q j := by
  obtain ⟨hx,w,t,hw,ht,h0,h1,h⟩ := short_sine_path hd
  let p (i : Fin D) := (1/2:ℝ)^i.val*w i
  let q (i : Fin D) := (2:ℝ)^i.val*w i
  obtain ⟨hp,sp⟩ := short_normalize_pos hd p (fun i => mul_pos (by positivity) (hw i))
  obtain ⟨hq,sq⟩ := short_normalize_pos hd q (fun i => mul_pos (by positivity) (hw i))
  refine ⟨hx,fun i => p i / ∑ j, p j,fun i => q i / ∑ j, q j,t,hp,hq,sp,sq,ht,h0,h1,?_⟩
  intro i j hij
  obtain ⟨hl,hr⟩ := h i j hij
  simp only [p,q,← hij,pow_succ]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (1/5)*(1/2:ℝ)^i.val/(∑ k : Fin D, (1/2:ℝ)^k.val*w k) * hl
  · linear_combination (4/5)*(2:ℝ)^i.val/(∑ k : Fin D, (2:ℝ)^k.val*w k) * hl
  · linear_combination (2/5)*(1/2:ℝ)^i.val/(∑ k : Fin D, (1/2:ℝ)^k.val*w k) * hr
  · linear_combination (2/5)*(2:ℝ)^i.val/(∑ k : Fin D, (2:ℝ)^k.val*w k) * hr

theorem short_sine {D : ℕ} (hd : 2 ≤ D) :
    let x := 4/5*cos (π/((D:ℝ)+1))
    x ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ p q t : Fin D → ℝ,
      (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, i.val=0 → t i=0) ∧
      (∀ i, i.val+1=D → t i=1) ∧
      ∀ i j : Fin D, i.val+1=j.val →
        x*p j*t j ≤ (1/5)*p i ∧ x*q j*t j ≤ (4/5)*q i ∧
        x*p i*(1-t i) ≤ (4/5)*p j ∧ x*q i*(1-t i) ≤ (1/5)*q j := by
  obtain ⟨hx,p,q,t,hp,hq,sp,sq,ht,h0,h1,h⟩ := short_sine_eq hd
  refine ⟨hx,p,q,t,hp,hq,sp,sq,ht,h0,h1,?_⟩
  intro i j hij
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i j hij
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

end QuantumCommon
