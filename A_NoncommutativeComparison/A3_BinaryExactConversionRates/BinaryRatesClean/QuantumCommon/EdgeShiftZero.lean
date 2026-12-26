import QuantumCommon.EdgeShift

/-! Remove zero-weight letters before applying shift rigidity.
The total mass of the kernel need not be one. -/
namespace QuantumCommon
variable {ι : Type} [Fintype ι]

theorem shift_rigid_nn (w d : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : 0 < f 0) (ht : ∃ R : ℝ, ∀ t, R ≤ |t| → f t ≤ f 0 / 2)
    (hb : ∀ t, f t ≤ 1) (h : ∀ t, f t ≤ ∑ i, w i * f (t + d i)) :
    ∀ i, 0 < w i → d i = 0 := by
  have cut (u : ι → ℝ) (hu : ∀ i, w i = 0 → u i = 0) :
      (∑ i : {i // 0 < w i}, u i) = ∑ i, u i := by
    have he := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) u
    have hz : (∑ i : {i // ¬ 0 < w i}, u i) = 0 :=
      Finset.sum_eq_zero (fun i _ => hu i (le_antisymm (le_of_not_gt i.2) (hw i)))
    rwa [hz,add_zero] at he
  have hsum : (∑ i : {i // 0 < w i}, w i) = 1 := (cut w (fun _ e => e)).trans hs
  have favg (t : ℝ) : f t ≤ ∑ i : {i // 0 < w i}, w i * f (t + d i) := by
    rw [cut (fun i => w i * f (t + d i)) (fun i e => by rw [e,zero_mul])]
    exact h t
  have res := shift_rigid (fun i : {i // 0 < w i} => w i) (fun i => d i) f
    (fun i => i.2) hsum hp ht hb favg
  exact fun i hi => res ⟨i,hi⟩

theorem shift_normalized (w d : ι → ℝ) (f : ℝ → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (hs : ∑ i, w i = c)
    (hp : 0 < f 0) (ht : ∃ R : ℝ, ∀ t, R ≤ |t| → f t ≤ f 0 / 2)
    (hb : ∀ t, f t ≤ 1) (h : ∀ t, c*f t ≤ ∑ i, w i * f (t + d i)) :
    ∀ i, 0 < w i → d i = 0 := by
  let v := fun i => w i / c
  have hv : ∀ i, 0 ≤ v i := fun i => div_nonneg (hw i) hc.le
  have hs' : ∑ i, v i = 1 := by
    unfold v
    rw [← Finset.sum_div,hs,div_self hc.ne']
  have h' (t : ℝ) : f t ≤ ∑ i, v i * f (t + d i) := by
    simp only [v,div_mul_eq_mul_div,← Finset.sum_div]
    exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact h t)
  exact fun i hi => shift_rigid_nn v d f hv hs' hp ht hb h' i (div_pos hi hc)

end QuantumCommon
