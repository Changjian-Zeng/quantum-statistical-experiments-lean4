import TiltSpace

noncomputable section
namespace CircleLimits

variable {L : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ}

theorem mix_upper (m : Mixes p h) {x y : (L → ℝ) × ℝ}
    (hx : x ∈ upperSetOf p h) (hy : y ∈ upperSetOf p h) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ closure (upperSetOf p h) := by
  obtain ⟨i, ei, ti⟩ := hx
  obtain ⟨j, ej, tj⟩ := hy
  let f : ℝ → (L → ℝ) × ℝ := fun ε => (a • x.1 + b • y.1, a*x.2 + b*y.2 + ε)
  have cf : Continuous f := by unfold f; fun_prop
  have inc : Set.Ioi 0 ⊆ f ⁻¹' closure (upperSetOf p h) := by
    intro ε he
    obtain ⟨k, ek, tk⟩ := m i j a b ha hb hab ε he
    rw [ei, ej] at ek
    exact subset_closure ⟨k, ek, tk.trans (add_le_add_left
      (add_le_add (mul_le_mul_of_nonneg_left ti ha) (mul_le_mul_of_nonneg_left tj hb)) ε)⟩
  have hz : (0 : ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
  have e : f 0 = a • x + b • y := by unfold f; rw [add_zero]; rfl
  rw [← e]
  exact closure_minimal inc (isClosed_closure.preimage cf) hz

theorem mix_closure (m : Mixes p h) : Convex ℝ (closure (upperSetOf p h)) := by
  intro x hx y hy a b ha hb hab
  let S := upperSetOf p h
  let f : ((L → ℝ) × ℝ) × ((L → ℝ) × ℝ) → (L → ℝ) × ℝ :=
    fun z => a • z.1 + b • z.2
  have cf : Continuous f := by unfold f; fun_prop
  have inc : S ×ˢ S ⊆ f ⁻¹' closure S := fun _ hz => mix_upper m hz.1 hz.2 ha hb hab
  have xy : (x, y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  exact closure_minimal inc (isClosed_closure.preimage cf) xy

end CircleLimits

#print axioms CircleLimits.mix_upper
#print axioms CircleLimits.mix_closure
