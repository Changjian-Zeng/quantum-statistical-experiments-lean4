import NcRep
import NcRepSmall

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Classical Matrix.Norms.Operator
variable {T : Type} [Preorder T] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}

abbrev GroupRows (r : T) := {i : T // i ≤ r ∧ r ≤ i}
abbrev GroupBelow (r : T) := {j : T // j < r}
abbrev GroupRest (r : T) := Unit ⊕ GroupBelow r

def groupSelf (r : T) : GroupRows r := ⟨r,le_rfl,le_rfl⟩

scoped notation "GroupRep" => (fun {T : Type} [Preorder T] (p : T → (Unit ⊕ T) → ℝ)
    (r : T) =>
  Matrix.submatrix (Rep p) (Subtype.val : GroupRows r → T) (Subtype.val : GroupRows r → T))

def GroupWeight (p : T → (Unit ⊕ T) → ℝ) (r : T) (i : GroupRows r) : GroupRest r → ℝ :=
  Sum.elim (fun _ => p i.val (.inl ())) (fun j => p i.val (.inr j.val))

def GroupFeed {M : Type} (B F : T → M) (r : T) (i : GroupRows r) : GroupRest r → M :=
  Sum.elim (fun _ => B i.val) (fun j => F j.val)

omit [DecidableEq T] in
theorem group_partition {M : Type} [AddCommMonoid M] (r : T)
    (f : T → M) (hf : ∀ j, ¬j ≤ r → f j = 0) :
    ∑ j, f j = (∑ j : GroupRows r, f j.val) + ∑ j : GroupBelow r, f j.val := by
  let s := univ.filter fun j => j ≤ r
  have he : ∑ j ∈ s, f j = ∑ j, f j :=
    sum_subset (subset_univ _) (fun j _ hj => hf j fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [← he,← sum_filter_add_sum_filter_not s (fun j => r ≤ j)]
  have h1 (j : T) : j ∈ s.filter (fun j => r ≤ j) ↔ j ≤ r ∧ r ≤ j := by simp [s]
  have h2 (j : T) : j ∈ s.filter (fun j => ¬ r ≤ j) ↔ j < r := by
    simp [s,lt_iff_le_not_ge]
  exact congrArg₂ (· + ·) (sum_subtype _ h1 f) (sum_subtype _ h2 f)

omit [Fintype T] [DecidableEq T] in
theorem group_off (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) {r : T}
    (i : GroupRows r) (j : T) (h : ¬j ≤ r) : Rep p i.val j = 0 :=
  by_contra fun hn => h ((ht i j hn).trans i.property.1)

omit [DecidableEq T] in
theorem group_total (hs : ∀ i, ∑ j, p i j = 1)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (r : T) (i : GroupRows r) :
    (∑ j, GroupRep p r i j) + ∑ k, GroupWeight p r i k = 1 := by
  have hh := rep_sum hs i.val
  rw [group_partition r _ (group_off ht i)] at hh
  rw [Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit)]
  exact (add_left_comm _ _ _).trans hh

omit [Fintype T] [DecidableEq T] in
theorem group_nonneg (hp : ∀ i j, 0 ≤ p i j) (r : T)
    (i : GroupRows r) (j : GroupRest r) : 0 ≤ GroupWeight p r i j := by
  rcases j with _ | j
  · exact hp i (.inl ())
  · exact hp i (.inr j.val)

end NoncommutingTargetRates
