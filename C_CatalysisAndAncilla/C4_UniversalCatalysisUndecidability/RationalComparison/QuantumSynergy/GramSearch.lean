import QuantumSynergy.GramSearchSum

namespace QuantumSynergy

variable {α : Type} [Primcodable α] {n m : ℕ}

private def every : {r : ℕ} → (Fin r → Bool) → Bool
  | 0, _ => true
  | _ + 1, f => f 0 && every (fun i => f i.succ)

private theorem every_iff (v : Fin n → Bool) : every v = true ↔ ∀ i, v i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih => rw [every, Bool.and_eq_true, ih, Fin.forall_fin_succ]

private theorem comp_every {f : α → Fin n → Bool} (hf : ∀ i, Computable (fun x => f x i)) :
    Computable fun x => every (f x) := by
  induction n with
  | zero => exact Computable.const true
  | succ n ih =>
    exact Primrec.and.to_comp.comp (hf 0) (ih (f := fun x i => f x i.succ) fun i => hf i.succ)

private theorem comp_entry {A : α → Fin m → Fin n → Triple} (ha : Computable A)
    (i : Fin m) (j : Fin n) : Computable fun x => A x i j :=
  Computable.fin_app.comp (Computable.fin_app.comp ha (Computable.const i)) (Computable.const j)

theorem gram_search {α : Type} [Primcodable α] {n m : ℕ}
    (G : α → Fin n → Fin n → Triple) (hg : Computable G)
    (ok : ∀ x, ∃ V : Fin m → Fin n → Triple,
      ∀ i j, (∑ k, value (V k i) * value (V k j)) = value (G x i j)) :
    ∃ V : α → Fin m → Fin n → Triple, Computable V ∧
      ∀ x i j, (∑ k, value (V x k i) * value (V x k j)) = value (G x i j) := by
  let check (x : α) (V : Fin m → Fin n → Triple) := every fun i => every fun j =>
    teq (tSum fun k => ttimes (V k i) (V k j)) (G x i j)
  have spec (x) (V) : check x V = true ↔
      ∀ i j, (∑ k, value (V k i) * value (V k j)) = value (G x i j) := by
    simp only [check, every_iff, teq_iff, value_sum, value_times]
  have test : Computable₂ check := by
    apply Computable₂.mk
    unfold check
    apply comp_every
    intro i
    apply comp_every
    intro j
    refine prim_teq.to_comp.comp ?_ ((comp_entry hg i j).comp Computable.fst)
    apply comp_sum
    intro k
    exact prim_times.to_comp.comp (comp_entry Computable.snd k i) (comp_entry Computable.snd k j)
  obtain ⟨V, hv, good⟩ := effective_selection check test (fun x => by
    obtain ⟨A, ha⟩ := ok x
    exact ⟨A, (spec x A).mpr ha⟩)
  exact ⟨V, hv, fun x => (spec x _).mp (good x)⟩

end QuantumSynergy
