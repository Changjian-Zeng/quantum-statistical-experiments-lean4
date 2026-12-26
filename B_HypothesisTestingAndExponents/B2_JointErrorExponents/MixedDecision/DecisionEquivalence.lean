import WordChannel

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H K : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

variable {X : I → Mat H} {Y : I → Mat K} {P : CPTPMap H K} {R : CPTPMap K H}

omit [LinearOrder I] in
theorem decision_pull (h : ∀ i, P.apply (X i) = Y i) :
    Set.range (error Y) ⊆ Set.range (error X) := by
  rintro _ ⟨M,rfl⟩
  obtain ⟨N,hN⟩ := pull P M
  refine ⟨N,?_⟩
  funext i
  rw [error,error,hN,h]

omit [LinearOrder I] in
theorem decision_range (h : ∀ i, P.apply (X i) = Y i) (k : ∀ i, R.apply (Y i) = X i) :
    Set.range (error X) = Set.range (error Y) :=
  Set.Subset.antisymm (decision_pull k) (decision_pull h)

omit [Fintype I] in
theorem binary_range (h : ∀ i, P.apply (X i) = Y i) (k : ∀ i, R.apply (Y i) = X i)
    (e : Edge I) : Set.range (error (binary X e)) = Set.range (error (binary Y e)) := by
  apply decision_range (P := P) (R := R)
  · intro b; cases b <;> exact h _
  intro b; cases b <;> exact k _

omit [Fintype I] in
theorem placed_range (h : ∀ i, P.apply (X i) = Y i) (k : ∀ i, R.apply (Y i) = X i)
    (e : Edge I) : Set.range (edgeError X e) = Set.range (edgeError Y e) := by
  rw [edgeError,edgeError,Set.range_comp,Set.range_comp,binary_range h k e]

theorem objective_equal {J U V : Type} {f : U → J → ℝ} {g : V → J → ℝ}
    (he : Set.range f = Set.range g) (a : (J → ℝ) → ℝ) :
    optimum a f = optimum a g := by
  change sInf (Set.range (a ∘ f)) = sInf (Set.range (a ∘ g))
  rw [Set.range_comp,Set.range_comp,he]

theorem pair_value_equal (h : ∀ i, P.apply (X i) = Y i) (k : ∀ i, R.apply (Y i) = X i)
    (w : I → ℝ) : pairSum X w = pairSum Y w :=
  Finset.sum_congr rfl fun e _ => objective_equal (placed_range h k e) (weighted w)

theorem aggregate_monotone (h : ∀ i, P.apply (X i) = Y i) :
    Set.range (aggregate Y) ⊆ Set.range (aggregate X) := by
  rintro _ ⟨M,rfl⟩
  have eq (e : Edge I) : ∃ N, edgeError X e N = edgeError Y e (M e) := by
    have t (b) : P.apply (binary X e b) = binary Y e b := by cases b <;> exact h _
    obtain ⟨N,hN⟩ := decision_pull t (Set.mem_range_self (M e))
    exact ⟨N,congrArg (place e) hN⟩
  choose N hn using eq
  exact ⟨N,Finset.sum_congr rfl fun e _ => hn e⟩

theorem decision_preservation (h : ∀ i, P.apply (X i) = Y i) (k : ∀ i, R.apply (Y i) = X i) :
    Set.range (error X) = Set.range (error Y) ∧
    (∀ e, Set.range (edgeError X e) = Set.range (edgeError Y e)) ∧
    Set.range (aggregate X) = Set.range (aggregate Y) ∧
    (∀ f, optimum f (error X) = optimum f (error Y)) ∧
    (∀ w, pairSum X w = pairSum Y w) :=
  ⟨decision_range h k,placed_range h k,
    Set.Subset.antisymm (aggregate_monotone k) (aggregate_monotone h),
    objective_equal (decision_range h k),pair_value_equal h k⟩

end MultipleDecisions
