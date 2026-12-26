import QuantumCommon.IndexSamples

namespace QuantumCommon

variable {I : Type} [Fintype I] {w a v b : I → ℝ}

theorem indexFrequency_single (w : I → ℝ) (ha : Function.Injective a) (i : I) :
    (∑ j with a j = a i, w j) = w i := by
  classical
  rw [Finset.sum_filter]
  simp [ha.eq_iff]

theorem indexFrequency_perm (hw : ∀ i, 0 < w i) (ha : Function.Injective a)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i, w i * Real.exp (a i * t)) = ∑ j, v j * Real.exp (b j * t)) :
    ∃ e : Equiv.Perm I, b ∘ e = a := by
  classical
  have hx (i : I) : ∃ j, b j = a i := by
    by_contra! hc
    have he := indexSum_weight_eq_on_Icc w a v b h (a i)
    rw [indexFrequency_single w ha i] at he
    have hh : w i = 0 := by simpa [hc] using he
    exact (hw i).ne' hh
  choose f hf using hx
  have hi : Function.Injective f := by
    intro i j e
    apply ha
    rw [← hf i, ← hf j,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),funext hf⟩

theorem indexFrequency_weights (ha : Function.Injective a)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i, w i * Real.exp (a i * t)) = ∑ j, v j * Real.exp (a j * t)) :
    w = v := by
  funext i
  have e := indexSum_weight_eq_on_Icc w a v a h (a i)
  rwa [indexFrequency_single _ ha i,indexFrequency_single _ ha i] at e

theorem indexFrequency_log {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) (hne : d 0 ≠ d 1) :
    Function.Injective (fun i => Real.log (d i)) := by
  intro i j h
  have h' := congrArg Real.exp h
  change Real.exp (Real.log (d i)) = Real.exp (Real.log (d j)) at h'
  rw [Real.exp_log (hd i),Real.exp_log (hd j)] at h'
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hne h').elim | exact (hne h'.symm).elim

end QuantumCommon
