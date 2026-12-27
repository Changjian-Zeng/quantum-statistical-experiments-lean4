import ChKrausFirst

namespace ChebyshevSelector
open Polynomial Finset
variable {D : Type} [DecidableEq D] {d k : ℕ} {f g : Finset D → ℝ}

theorem Low.selected (S : Finset D) :
    Low S.card (fun A => if S ⊆ A then (1:ℝ) else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [card_empty,empty_subset,ite_true]
    exact Low.const 1
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj]
    have he := ih.mul (Low.slot j)
    convert he using 1
    ext A
    by_cases h : S ⊆ A <;> by_cases hh : j ∈ A <;> simp [insert_subset_iff,h,hh]

theorem Low.restrict (S : Finset D) {r : Finset {j // j ∉ S} → ℝ} (hr : Low d r) :
    Low d (fun A => r (A.subtype (fun j => j ∉ S))) := by
  induction hr with
  | const c => exact Low.const c
  | slot j =>
    simp only [mem_subtype]
    exact Low.slot j.val
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | mono _ h ih => exact ih.mono h

theorem Low.select (S : Finset D) {r : Finset {j // j ∉ S} → ℝ} (hr : Low d r) :
    Low (S.card + d)
      (fun A => if S ⊆ A then r (A.subtype (fun j => j ∉ S)) else 0) := by
  have he := (Low.selected S).mul (hr.restrict S)
  simpa only [ite_mul,one_mul,zero_mul] using he

variable [Fintype D]

theorem selected_columns (S : Finset D) (z : ℝ[X])
    (hz : ∀ t ∈ Set.Icc (S.card:ℝ) (Fintype.card D), 0 ≤ z.eval t) :
    ∃ N : ℕ, ∃ r : Fin (N+1) → Finset D → ℝ,
      (∀ i, Low (S.card + z.natDegree) (r i)) ∧
      (∀ A, ∑ i, (r i A)^2 = if S ⊆ A then z.eval (A.card:ℝ) else 0) ∧
      r 0 S = Real.sqrt (z.eval (S.card:ℝ)) ∧ (∀ i : Fin N, r i.succ S = 0) ∧
      (∀ i A, ¬ S ⊆ A → r i A = 0) := by
  have he : (S.card:ℝ) + Fintype.card {j // j ∉ S} = Fintype.card D := by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,Nat.cast_sub S.card_le_univ]
    ring
  obtain ⟨N,r,hr,hs,hf,hg⟩ := mode_columns (D := {j // j ∉ S}) S.card z
    (by rw [he]; exact hz)
  let p := fun j => j ∉ S
  have hp : S.subtype p = ∅ := subtype_eq_empty.mpr (fun _ h => h)
  refine ⟨N,fun i A => if S ⊆ A then r i (A.subtype p) else 0,
    fun i => (hr i).select S,?_,?_,?_,?_⟩
  · intro A
    by_cases h : S ⊆ A
    · have ha : (S.card:ℝ) + (A.subtype p).card = A.card := by
        unfold p
        rw [card_subtype,filter_notMem_eq_sdiff,card_sdiff_of_subset h,
          Nat.cast_sub (card_le_card h)]
        ring
      simp only [ite_eq_left h,hs,ha]
    · simp [h]
  · simpa only [ite_eq_left Subset.rfl,hp] using hf
  · intro i
    simpa only [ite_eq_left Subset.rfl,hp] using hg i
  · intro i A h
    exact ite_eq_right h

end ChebyshevSelector
