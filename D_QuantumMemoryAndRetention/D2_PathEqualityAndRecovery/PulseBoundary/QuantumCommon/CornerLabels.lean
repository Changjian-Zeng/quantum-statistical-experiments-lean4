import QuantumCommon.CornerFamily

/-! A common finite subexperiment determines the full commutant and
every exact self-conversion bound, even for infinitely many labels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Module

variable {N : ℕ} {σ : Type} (X : σ → Matrix (Fin N) (Fin N) ℂ)

private theorem corner_labels_span :
    ∃ s : Finset σ, s.card ≤ N^2 ∧ ∀ i,
      X i ∈ Submodule.span ℂ (Set.range (fun j : ↥s => X j.val)) := by
  classical
  let M := Matrix (Fin N) (Fin N) ℂ
  let S (s : Finset σ) := Submodule.span ℂ (Set.range (fun j : ↥s => X j.val))
  have hd : finrank ℂ M = N^2 := by
    let e : M ≃ₗ[ℂ] (Fin N × Fin N → ℂ) :=
      { toFun := fun A z => A z.1 z.2
        invFun := fun f => Matrix.of fun i j => f (i,j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
  have hbound (s : Finset σ) : finrank ℂ (S s) ≤ N^2 :=
    (S s).finrank_le.trans_eq hd
  have aux (n : ℕ) : ∃ s : Finset σ, s.card ≤ finrank ℂ (S s) ∧
      ((∀ i, X i ∈ S s) ∨ n ≤ finrank ℂ (S s)) := by
    induction n with
    | zero => exact ⟨∅,Nat.zero_le _,Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨s,hs,h⟩ := ih
      by_cases hfull : ∀ i, X i ∈ S s
      · exact ⟨s,hs,Or.inl hfull⟩
      have hn := h.resolve_left hfull
      push Not at hfull
      obtain ⟨i,hi⟩ := hfull
      have hle : S s ≤ S (insert i s) := by
        apply Submodule.span_mono
        rintro _ ⟨j,rfl⟩
        exact ⟨⟨j.val,Finset.mem_insert_of_mem j.property⟩,rfl⟩
      have hnew : X i ∈ S (insert i s) :=
        Submodule.subset_span ⟨⟨i,Finset.mem_insert_self _ _⟩,rfl⟩
      have hlt : S s < S (insert i s) := lt_of_le_not_ge hle (fun hz => hi (hz hnew))
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      exact ⟨insert i s, (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ hs).trans hdim), Or.inr ((Nat.succ_le_succ hn).trans hdim)⟩
  obtain ⟨s,hs,h⟩ := aux (N^2+1)
  exact ⟨s,hs.trans (hbound s),h.resolve_right (Nat.not_succ_le_self _ ∘
    fun hle => hle.trans (hbound s))⟩

/-- The list and its size bound are independent of the channel and k. -/
theorem corner_finite_labels_bound :
    ∃ s : Finset σ, s.card ≤ N^2 ∧
      rowComm (fun i : ↥s => X i.val) = rowComm X ∧ ∀ k,
      RankExact k (fun i : ↥s => X i.val) (fun i : ↥s => X i.val) ↔ RankExact k X X := by
  obtain ⟨s,hs,hspan⟩ := corner_labels_span X
  refine ⟨s,hs,?_,?_⟩
  · ext A
    constructor
    · intro h i
      have aux (B) (hb : B ∈ Submodule.span ℂ (Set.range (fun j : ↥s => X j.val))) :
          A * B = B * A := by
        induction hb using Submodule.span_induction with
        | mem C hc => obtain ⟨j,rfl⟩ := hc; exact h j
        | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
        | add C D _ _ hc hd => rw [Matrix.mul_add, Matrix.add_mul, hc, hd]
        | smul c C _ hc => rw [Matrix.mul_smul, Matrix.smul_mul, hc]
      exact aux _ (hspan i)
    · exact fun h i => h i.val
  · intro k
    constructor
    · rintro ⟨Φ,hr,hx⟩
      refine ⟨Φ,hr,fun i => ?_⟩
      have aux (B) (hb : B ∈ Submodule.span ℂ (Set.range (fun j : ↥s => X j.val))) :
          Φ.toLinearMap B = B := by
        induction hb using Submodule.span_induction with
        | mem C hc => obtain ⟨j,rfl⟩ := hc; exact hx j
        | zero => exact map_zero _
        | add C D _ _ hc hd => rw [map_add, hc, hd]
        | smul c C _ hc => rw [map_smul, hc]
      exact aux _ (hspan i)
    · rintro ⟨Φ,hr,hx⟩
      exact ⟨Φ,hr,fun i => hx i.val⟩

theorem corner_finite_labels :
    ∃ s : Finset σ, rowComm (fun i : ↥s => X i.val) = rowComm X ∧ ∀ k,
      RankExact k (fun i : ↥s => X i.val) (fun i : ↥s => X i.val) ↔ RankExact k X X := by
  obtain ⟨s,_,h⟩ := corner_finite_labels_bound X
  exact ⟨s,h⟩

end QuantumCommon
