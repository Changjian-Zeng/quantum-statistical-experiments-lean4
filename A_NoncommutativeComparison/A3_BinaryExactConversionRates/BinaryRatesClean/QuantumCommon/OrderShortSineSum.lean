import QuantumCommon.OrderShortSine

/-! The two weighted path recurrences, with zero terms beyond an end. -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 1100000

theorem short_sine_sum {D : ℕ} (hd : 2 ≤ D) :
    let x := 4/5*cos (π/((D:ℝ)+1))
    x ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ p q : Fin D → ℝ,
      (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      ∀ i : Fin D,
        x*p i = (if h : 0 < i.val then 1/5*p ⟨i.val-1,by omega⟩ else 0) +
          (if h : i.val+1 < D then 4/5*p ⟨i.val+1,h⟩ else 0) ∧
        x*q i = (if h : 0 < i.val then 4/5*q ⟨i.val-1,by omega⟩ else 0) +
          (if h : i.val+1 < D then 1/5*q ⟨i.val+1,h⟩ else 0) := by
  intro x
  obtain ⟨hx,p,q,t,hp,hq,sp,sq,ht,h0,h1,h⟩ := short_sine_eq hd
  refine ⟨hx,p,q,hp,hq,sp,sq,?_⟩
  intro i
  have he :
      x*p i*t i = (if h : 0 < i.val then 1/5*p ⟨i.val-1,by omega⟩ else 0) ∧
      x*q i*t i = (if h : 0 < i.val then 4/5*q ⟨i.val-1,by omega⟩ else 0) := by
    by_cases hi : 0 < i.val
    · obtain ⟨a,b,_⟩ := h ⟨i.val-1,by omega⟩ i (by simp only; omega)
      simpa only [dite_eq_left hi] using And.intro a b
    · simp [hi,h0 i (by omega)]
  have hf :
      x*p i*(1-t i) = (if h : i.val+1 < D then 4/5*p ⟨i.val+1,h⟩ else 0) ∧
      x*q i*(1-t i) = (if h : i.val+1 < D then 1/5*q ⟨i.val+1,h⟩ else 0) := by
    by_cases hi : i.val+1 < D
    · obtain ⟨_,_,a,b⟩ := h i ⟨i.val+1,hi⟩ rfl
      simpa only [dite_eq_left hi] using And.intro a b
    · simp [hi,h1 i (by omega)]
  rw [← he.1,← he.2,← hf.1,← hf.2]
  constructor <;> ring

end QuantumCommon
