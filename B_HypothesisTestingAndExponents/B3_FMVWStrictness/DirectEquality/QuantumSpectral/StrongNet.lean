import QuantumSpectral.OrderNet
import QuantumSpectral.StrongValue

/-! Order covers of the alternative family, uniform over block lengths. -/
namespace QuantumSpectral
open Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T U : Set (Space m)} {δ ε p r : ℝ} {n : ℕ}

/-- The covering family may include states outside the original set. -/
def OrderCover (T U : Set (Space m)) (ε : ℝ) : Prop :=
  ∀ Y ∈ T, ∃ X ∈ U, Real.exp (-ε) • Y ≤ X

theorem StrongFeasible.transfer (h : StrongFeasible S U n (r+ε) p)
    (ht : StateFamily T) (hu : StateFamily U) (hcov : OrderCover T U ε) :
    StrongFeasible S T n r p := by
  obtain ⟨f,hf,lo,hi⟩ := h
  refine ⟨f,hf,lo,fun Y hY => ?_⟩
  obtain ⟨X,hX,le⟩ := hcov Y hY
  have hy := (ht.2 _ hY).1
  have ep := Real.exp_pos (-ε)
  have b := (hf.trial.order (hy.smul ep.le) (hu.2 _ hX).1 le).trans (hi X hX)
  rw [hf.trial.scaling hy ep.le, ← Real.exp_nat_mul] at b
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((n:ℝ)*(-ε)))
  rw [← Real.exp_add, show (n:ℝ)*(-ε) + -n*r = -n*(r+ε) by ring]
  exact b

theorem best_transfer (hs : StateFamily S) (ht : StateFamily T) (hu : StateFamily U)
    (hcov : OrderCover T U ε) (n : ℕ) (r : ℝ) :
    bestSuccess S U n (r+ε) ≤ bestSuccess S T n r :=
  ((best_realized hs hu n (r+ε)).transfer ht hu hcov).le_best hs

theorem best_two_covers (hs : StateFamily S) (ht : StateFamily T) (hu : StateFamily U)
    (htu : OrderCover T U ε) (hut : OrderCover U T δ) (n : ℕ) (r : ℝ) :
    bestSuccess S U n (r+ε) ≤ bestSuccess S T n r ∧
    bestSuccess S T n r ≤ bestSuccess S U n (r-δ) := by
  refine ⟨best_transfer hs ht hu htu n r, ?_⟩
  simpa only [sub_add_cancel] using best_transfer hs hu ht hut n (r-δ)

theorem StateFamily.of_subset (ht : StateFamily T) (sub : U ⊆ T) (hne : U.Nonempty) :
    StateFamily U :=
  ⟨hne, fun _ hX => ht.2 _ (sub hX)⟩

theorem compact_order_cover (ht : StateFamily T) (hc : IsCompact T)
    (hpd : ∀ Y ∈ T, Y.PosDef) (he : 0 < ε) :
    ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧ F.Nonempty ∧ OrderCover T F ε := by
  let _ : CompactSpace ↥T := isCompact_iff_compactSpace.mp hc
  obtain ⟨s,hs⟩ := finite_order_net
    (continuous_subtype_val : Continuous (Subtype.val : ↥T → Space m))
    (fun Y => hpd _ Y.property) (Real.exp_pos (-ε)) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  let F := Subtype.val '' (↑s : Set ↥T)
  have cov : OrderCover T F ε := by
    intro Y hY
    obtain ⟨X,hX,le⟩ := hs ⟨Y,hY⟩
    exact ⟨X.val,⟨X,hX,rfl⟩,le⟩
  obtain ⟨Y,hY⟩ := ht.1
  obtain ⟨X,hX,_⟩ := cov Y hY
  refine ⟨F,?_,s.finite_toSet.image _,⟨X,hX⟩,cov⟩
  rintro _ ⟨Z,_,rfl⟩
  exact Z.property

theorem best_internal_net (ht : StateFamily T) (hc : IsCompact T)
    (hpd : ∀ Y ∈ T, Y.PosDef) (he : 0 < ε) :
    ∃ F : Set (Space m), F ⊆ T ∧ F.Finite ∧ F.Nonempty ∧
      ∀ S, StateFamily S → ∀ (n : ℕ) (r : ℝ),
        bestSuccess S F n (r+ε) ≤ bestSuccess S T n r ∧
        bestSuccess S T n r ≤ bestSuccess S F n r := by
  obtain ⟨F,sub,fin,ne,cov⟩ := compact_order_cover ht hc hpd he
  refine ⟨F,sub,fin,ne,fun S hs n r => ?_⟩
  exact ⟨best_transfer hs ht (ht.of_subset sub ne) cov n r,
    best_restrict hs ht hs (Subset.refl S) sub n le_rfl⟩

end QuantumSpectral
