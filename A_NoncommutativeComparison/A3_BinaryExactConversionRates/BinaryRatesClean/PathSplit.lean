import SimplePacket

noncomputable section
namespace TraceStates
open SingleSign
set_option maxHeartbeats 1600000

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem path_map (f : α → β) (hf : Function.Injective f) (l : List α) (i : Option α) :
    Option.map f (pathSwap l i) = pathSwap (l.map f) (Option.map f i) := by
  induction l with
  | nil => simp [pathSwap]
  | cons a l ih =>
    have e (j : Option α) : Option.map f (Equiv.swap none (some a) j) =
        Equiv.swap none (some (f a)) (Option.map f j) := by
      cases j with
      | none => simp
      | some b =>
        by_cases h : b = a
        · subst b
          simp
        · simp [Equiv.swap_apply_def, h, hf.ne h]
    change Option.map f (Equiv.swap none (some a) (pathSwap l i)) =
      Equiv.swap none (some (f a)) (pathSwap (l.map f) (Option.map f i))
    rw [e, ih]

theorem path_fixed {a : α} {l : List α} (h : a ∉ l) : pathSwap l (some a) = some a := by
  induction l with
  | nil => simp [pathSwap]
  | cons b l ih =>
    have u : a ≠ b := fun e => h (e ▸ List.mem_cons_self)
    have v : a ∉ l := fun m => h (List.mem_cons_of_mem b m)
    change Equiv.swap none (some b) (pathSwap l (some a)) = some a
    rw [ih v]
    simp [Equiv.swap_apply_def, u]

theorem path_split (l : List α) (h : l.Nodup) :
    ∃ e : (Option (Fin l.length) ⊕ {i : α // i ∉ l}) ≃ Option α, ∀ i,
      e ((Equiv.Perm.sumCongr (pathSwap (List.finRange l.length))
        (1 : Equiv.Perm {i : α // i ∉ l})) i) = pathSwap l (e i) := by
  let F : Option (Fin l.length) ⊕ {i : α // i ∉ l} → Option α :=
    Sum.elim (Option.map l.get) (fun a => some a.val)
  have inj := List.nodup_iff_injective_get.mp h
  have hf : Function.Bijective F := by
    constructor
    · rintro (a|a) (b|b) e
      · cases a <;> cases b <;> simp [F] at e ⊢
        exact inj e
      · cases a with
        | none => cases e
        | some i =>
          have k : l.get i = b.val := Option.some.inj e
          exact (b.property (k ▸ l.get_mem i)).elim
      · cases b with
        | none => cases e
        | some j =>
          have k : a.val = l.get j := Option.some.inj e
          exact (a.property (k.symm ▸ l.get_mem j)).elim
      · exact congrArg Sum.inr (Subtype.ext (Option.some.inj e))
    · rintro (_|a)
      · exact ⟨.inl none, rfl⟩
      by_cases m : a ∈ l
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
        exact ⟨.inl (some i), rfl⟩
      · exact ⟨.inr ⟨a,m⟩, rfl⟩
  refine ⟨Equiv.ofBijective F hf, ?_⟩
  rintro (i|i)
  · have a := path_map l.get inj (List.finRange l.length) i
    rw [List.map_get_finRange] at a
    exact a
  · exact (path_fixed i.property).symm

end TraceStates

#print axioms TraceStates.path_map
#print axioms TraceStates.path_fixed
#print axioms TraceStates.path_split
