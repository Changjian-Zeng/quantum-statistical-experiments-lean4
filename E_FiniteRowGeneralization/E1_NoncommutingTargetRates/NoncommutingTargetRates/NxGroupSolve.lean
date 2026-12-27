import NxGroupReport
import NxGroupRec

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Classical Matrix.Norms.Operator
variable {T : Type} [Preorder T] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}

def GroupTail {M : Type} (r : T) (B : T → M) (low : GroupBelow r → M)
    (i : GroupRows r) : GroupRest r → M :=
  Sum.elim (fun _ => B i.val) low

omit [DecidableEq T] in
theorem group_solve {M : Type} [AddCommMonoid M] [Module ℂ M]
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i)
    (A : T → Type) (good : ∀ i, A i → Prop) (value : T → ∀ j, A j → M)
    (B : T → M) (req : T → M → Prop)
    (hs : ∀ (r : T) (low : ∀ j : GroupBelow r, A j.val), (∀ j, good j.val (low j)) →
      ∃ block : ∀ j : GroupRows r, A j.val, (∀ j, good j.val (block j)) ∧
        ∀ i : GroupRows r, req i.val
          ((∑ j, (GroupRep p r i j : ℂ) • value i.val j.val (block j)) +
            ∑ k, (GroupWeight p r i k : ℂ) •
              GroupTail r B (fun j => value i.val j.val (low j)) i k)) :
    ∃ full : ∀ i, A i, (∀ i, good i (full i)) ∧ ∀ i,
      req i ((∑ j, (Rep p i j : ℂ) • value i j (full j)) + (Fail p i : ℂ) • B i) := by
  refine group_recursion A good (fun i full =>
    req i ((∑ j, (Rep p i j : ℂ) • value i j (full j)) + (Fail p i : ℂ) • B i)) ?_
  intro r low hl
  obtain ⟨block,hb,he⟩ := hs r low hl
  refine ⟨block,hb,?_⟩
  intro full hf hg i
  dsimp only
  rw [group_weighted ht B (fun t => value i.val t (full t)) r i]
  refine Eq.mpr (congrArg (req i.val) ?_) (he i)
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [hg]
  · rcases k with _ | j
    · rfl
    · change (GroupWeight p r i (.inr j) : ℂ) • value i.val j.val (full j.val) = _
      rw [hf]
      rfl

end NoncommutingTargetRates
