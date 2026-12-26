import FiniteEnvelope

noncomputable section

namespace SphereCalculus

theorem menu_selector {I : Type*} (f : I → (Unit → ℂ) → ℝ) (c : ∀ i, Continuous (f i))
    (s : Finset I) (h : s.Nonempty) :
    ∃ k : (Unit → ℂ) → I, (∀ i, MeasurableSet {w | k w = i}) ∧
      ∀ w, k w ∈ s ∧ f (k w) w = s.inf' h (fun i => f i w) := by
  classical
  have sel (t : Finset I) (p : t.Nonempty) :
      ∃ k : (Unit → ℂ) → I, (∀ i, MeasurableSet {w | k w = i}) ∧
        ∀ w, k w ∈ t ∧ ∀ j ∈ t, f (k w) w ≤ f j w := by
    induction t using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty p).elim
    | @insert i t hi ih =>
      by_cases q : t.Nonempty
      · obtain ⟨k, mk, le⟩ := ih q
        let A := {w | ∀ j ∈ t, f i w ≤ f j w}
        have ma : MeasurableSet A := by
          have e : A = ⋂ j ∈ t, {w | f i w ≤ f j w} := by
            ext w
            simp [A]
          rw [e]
          exact (isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le (c i) (c j)).measurableSet
        refine ⟨fun w => if w ∈ A then i else k w, ?_, ?_⟩
        · intro j
          have eq : {w | (if w ∈ A then i else k w) = j} =
              (A ∩ {_w : Unit → ℂ | i = j}) ∪ (Aᶜ ∩ {w | k w = j}) := by
            ext w
            by_cases u : w ∈ A <;> simp [u]
          rw [eq]
          exact (ma.inter (by by_cases e : i = j <;> simp [e])).union (ma.compl.inter (mk j))
        · intro w
          by_cases u : w ∈ A
          · simp only [ite_eq_left u]
            refine ⟨Finset.mem_insert_self _ _, ?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact le_rfl
            · exact u j hj
          · simp only [ite_eq_right u]
            refine ⟨Finset.mem_insert_of_mem (le w).1, ?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact le_of_not_ge fun bad => u fun l hl => bad.trans ((le w).2 l hl)
            · exact (le w).2 j hj
      · rw [Finset.not_nonempty_iff_eq_empty.mp q]
        refine ⟨fun _ => i, ?_, ?_⟩
        · intro j
          by_cases e : i = j <;> simp [e]
        · simp
  obtain ⟨k, mk, le⟩ := sel s h
  exact ⟨k, mk, fun w => ⟨(le w).1, le_antisymm (Finset.le_inf' h _ (le w).2)
    (Finset.inf'_le _ (le w).1)⟩⟩

end SphereCalculus

#print axioms SphereCalculus.menu_selector
