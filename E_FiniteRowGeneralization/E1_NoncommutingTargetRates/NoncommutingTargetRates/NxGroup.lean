import NxGroupPath

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Classical Matrix.Norms.Operator
variable {T : Type} [Preorder T] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}
variable {m l g : ℕ} {D : Type} [Fintype D] [DecidableEq D] {γ : T → ℝ}

omit [DecidableEq T] in
theorem group_solve_path (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i)
    (B : T → Super m D Unit Unit) (good req : T → Super m D Unit Unit → Prop)
    (hs : ∀ (r : T) (low : GroupBelow r → Super m D Unit Unit),
      (∀ j, good j.val (low j)) → (∀ j, PathForm D m l g γ r (low j)) →
      ∃ block : GroupRows r → Super m D Unit Unit,
        (∀ j, good j.val (block j)) ∧
        (∀ j t, j.val < t → PathForm D m l g γ t (block j)) ∧
        ∀ i : GroupRows r, req i.val
          ((∑ j, (GroupRep p r i j : ℂ) • block j) +
            ∑ k, (GroupWeight p r i k : ℂ) • GroupTail r B low i k)) :
    ∃ full : T → Super m D Unit Unit, (∀ i, good i (full i)) ∧
      ∀ i, req i ((∑ j, (Rep p i j : ℂ) • full j) + (Fail p i : ℂ) • B i) := by
  let ok (i : T) (H : Super m D Unit Unit) :=
    good i H ∧ ∀ t, i < t → PathForm D m l g γ t H
  have step (r : T) (low : GroupBelow r → Super m D Unit Unit)
      (hl : ∀ j, ok j.val (low j)) :
      ∃ block : GroupRows r → Super m D Unit Unit,
        (∀ j, ok j.val (block j)) ∧
        ∀ i : GroupRows r, req i.val
          ((∑ j, (GroupRep p r i j : ℂ) • block j) +
            ∑ k, (GroupWeight p r i k : ℂ) • GroupTail r B low i k) := by
    obtain ⟨block,hb,hp,he⟩ := hs r low (fun j => (hl j).1) (fun j => (hl j).2 r j.property)
    exact ⟨block,fun j => ⟨hb j,hp j⟩,he⟩
  obtain ⟨full,hf,he⟩ := group_solve ht (fun _ => Super m D Unit Unit)
    ok (fun _ _ H => H) B req step
  exact ⟨full,fun i => (hf i).1,he⟩

end NoncommutingTargetRates
