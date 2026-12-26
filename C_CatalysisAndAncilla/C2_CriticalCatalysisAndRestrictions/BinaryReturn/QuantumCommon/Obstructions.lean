import QuantumCommon.PositiveCenter

/-! Empty intersections, zero intersections, and propagation along active sets. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder

variable {ι ο τ : Type} [Fintype ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem crosses_self (X : τ → Matrix ι ι ℂ) (S : Set τ) :
    Crosses X S S ↔ ∃ v, InCommon X S v ∧ v ≠ 0 := by
  constructor
  · rintro ⟨v,w,hv,_,hne⟩
    refine ⟨v,hv,fun h => hne ?_⟩
    simp [h]
  · rintro ⟨v,hv,hne⟩
    exact ⟨v,v,hv,hv,fun he => hne (dotProduct_star_self_eq_zero.mp he)⟩

theorem crosses_empty (X : τ → Matrix ι ι ℂ) (S : Set τ) :
    Crosses X S ∅ ↔ Crosses X S S := by
  rw [crosses_self]
  constructor
  · rintro ⟨v,w,hv,_,hne⟩
    exact ⟨v,hv,fun h => hne (by simp [h])⟩
  · rintro ⟨v,hv,hne⟩
    exact ⟨v,v,hv,by simp [InCommon],fun he => hne (dotProduct_star_self_eq_zero.mp he)⟩

theorem no_cross_of_zero (S T : Set τ) (hz : ∀ v, InCommon X S v → v = 0) :
    ¬ Crosses X S T := by
  rintro ⟨v,w,hv,_,hne⟩
  exact hne (by simp [hz v hv])

theorem faithful_common_range [DecidableEq ι] (hx : ∀ i, (X i).PosDef) (ht : SupportTests X Y)
    (i j : τ) :
    LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin := by
  have htop (k : τ) : LinearMap.range (X k).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hx k).isUnit)
  exact le_antisymm (ht.2.1 i j (by rw [htop, htop])) (ht.2.1 j i (by rw [htop, htop]))

open CatalystCenterPetz
variable {h a b d : ℕ} {P : Experiment h a} {Q : Experiment h b} {K : Experiment h d}

def Coactive (D : MinimalCatalystCentralDecomp K) (i j : Fin h) : Prop :=
  ∃ t : Fin D.m, i ∈ D.activeSet t ∧ j ∈ D.activeSet t

/-- Equality of target supports propagates even when the endpoints never occur
in the same active set. -/
theorem fixed_chain_range (hb : 0 < b) (hx : IsFaithfulExperiment P)
    (hi : Function.Injective P) (hy : IsValidExperiment Q) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (hr : 0 < catalyticAsymptoticRate P Q K)
    {i j : Fin h} (e : Relation.EqvGen (Coactive D) i j) :
    LinearMap.range (Q i).mulVecLin = LinearMap.range (Q j).mulVecLin := by
  induction e with
  | rel i j he =>
    obtain ⟨t,hi',hj'⟩ := he
    exact faithful_common_range
      (fun k : ↥(D.activeSet t) => ((center_faithful_iff P).mp hx k).1)
      (fixed_active_tests hb hx hi hy hk D hr t) ⟨i,hi'⟩ ⟨j,hj'⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem fixed_zero_of_chain (hb : 0 < b) (hx : IsFaithfulExperiment P)
    (hi : Function.Injective P) (hy : IsValidExperiment Q) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K)
    {i j : Fin h} (e : Relation.EqvGen (Coactive D) i j)
    (hne : LinearMap.range (Q i).mulVecLin ≠ LinearMap.range (Q j).mulVecLin) :
    catalyticAsymptoticRate P Q K = 0 :=
  le_antisymm (le_of_not_gt fun hr => hne (fixed_chain_range hb hx hi hy hk D hr e)) bot_le

end QuantumCommon
