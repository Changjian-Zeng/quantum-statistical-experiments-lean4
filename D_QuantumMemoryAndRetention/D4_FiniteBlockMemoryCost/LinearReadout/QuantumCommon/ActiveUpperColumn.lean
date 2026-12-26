import QuantumCommon.ActiveUpperExact

/-! The nonzero words of a diagonal auxiliary are exactly those whose
letters all occur in a single column of its probability table. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker ComplexOrder
variable {σ : Type} {d a k : ℕ}
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {p : σ → Fin a → ℂ}

theorem active_diagonal_word (p : σ → Fin a → ℂ) (l : List σ) :
    (l.map (fun i => diagonal (p i))).prod ≠ 0 ↔
      ∃ j, ∀ i ∈ l, p i j ≠ 0 := by
  have he : (l.map (fun i => diagonal (p i))).prod =
      diagonal (fun j => (l.map (fun i => p i j)).prod) := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.prod_cons,ih,diagonal_mul_diagonal]; rfl
  have hp (j : Fin a) : (l.map (fun i => p i j)).prod ≠ 0 ↔ ∀ i ∈ l, p i j ≠ 0 := by
    induction l with
    | nil => simp
    | cons i l _ => simp
  rw [he]
  constructor
  · intro hn
    by_contra! h
    apply hn
    ext i j
    by_cases hej : i = j
    · subst j
      rw [diagonal_apply_eq, Matrix.zero_apply]
      by_contra hz
      obtain ⟨s,hs,hz'⟩ := h i
      exact (hp i).mp hz s hs hz'
    · rw [diagonal_apply_ne _ hej,Matrix.zero_apply]
  · rintro ⟨j,hj⟩ hz
    have h := congrArg (fun A => A j j) hz
    rw [diagonal_apply_eq,Matrix.zero_apply] at h
    exact (hp j).mpr hj h

theorem active_upper_columns [NeZero d] [NeZero a] (hx : ∀ i, (X i).PosDef)
    (hp : ∀ i j, 0 ≤ p i j) :
    ViaMemory k (fun i => X i ⊗ₖ diagonal (p i)) (fun i => X i ⊗ₖ diagonal (p i)) ↔
      ∀ j, ViaMemory k (fun i : {s // p s j ≠ 0} => X i.val)
                       (fun i : {s // p s j ≠ 0} => X i.val) := by
  classical
  rw [active_upper_diagonal hx hp]
  constructor
  · intro h j
    let Y := fun i : {s // p s j ≠ 0} => X i.val
    obtain ⟨s,_,hs⟩ := memory_finite_labels (NeZero.pos d) Y
    apply (hs k).mp
    let l := s.toList.map Subtype.val
    have hne : (l.map (fun i => diagonal (p i))).prod ≠ 0 := by
      apply (active_diagonal_word p l).mpr
      refine ⟨j,fun i hi => ?_⟩
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact x.property
    obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (h l hne)
    apply (memory_rank_iff _ _ _).mpr
    refine ⟨Φ,hr,fun i => ?_⟩
    have hl : i.val.val ∈ l := List.mem_map.mpr ⟨i.val,Finset.mem_toList.mpr i.property,rfl⟩
    exact hΦ ⟨i.val.val,hl⟩
  · intro h l hn
    obtain ⟨j,hj⟩ := (active_diagonal_word p l).mp hn
    obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (h j)
    exact (memory_rank_iff _ _ _).mpr ⟨Φ,hr,fun i => hΦ ⟨i.val,hj _ i.property⟩⟩

end QuantumCommon
