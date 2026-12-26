import PathSplit

noncomputable section
namespace TraceStates
open SingleSign

theorem path_on_list {α D : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (x : Option α → D) (h : x ∘ pathSwap l = x) : ∀ a ∈ l, x (some a) = x none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    have e (i : Option α) : x (Equiv.swap none (some a) (pathSwap l i)) = x i :=
      congrFun h i
    have head : x (some a) = x none := by
      have v := e (some a)
      rw [path_fixed ha,Equiv.swap_apply_right] at v
      exact v.symm
    have same (i : Option α) : x (Equiv.swap none (some a) i) = x i := by
      cases i with
      | none => rw [Equiv.swap_apply_left,head]
      | some b =>
        by_cases he : b = a
        · subst b
          rw [Equiv.swap_apply_right,head]
        · simp [Equiv.swap_apply_def,he]
    have tail : x ∘ pathSwap l = x := funext fun i => (same _).symm.trans (e i)
    intro b hb
    rcases List.mem_cons.mp hb with rfl|m
    · exact head
    · exact ih hn tail b m

theorem path_constant {D : Type} (k : ℕ) (x : Option (Fin k) → D)
    (h : x ∘ pathSwap (List.finRange k) = x) : x = fun _ => x none := by
  funext i
  cases i with
  | none => rfl
  | some j => exact path_on_list _ (List.nodup_finRange k) x h j (by simp)

end TraceStates

#print axioms TraceStates.path_on_list
#print axioms TraceStates.path_constant
