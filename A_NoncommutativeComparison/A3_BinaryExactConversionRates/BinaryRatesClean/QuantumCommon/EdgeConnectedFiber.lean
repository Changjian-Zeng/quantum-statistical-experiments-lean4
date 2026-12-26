import QuantumCommon.Weight

/-! Project a closed cover of a compact relation. Where the projections
meet, a connected fiber prevents a separation of the original cover. -/
namespace QuantumCommon
open Set

theorem compact_fiber_connected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {K : Set (X × Y)} (hK : IsCompact K)
    (hbase : IsPreconnected (Prod.fst '' K))
    (hvert : ∀ x, IsPreconnected {y | (x,y) ∈ K}) : IsPreconnected K := by
  rw [isPreconnected_closed_iff]
  intro L R hL hR hcov hne hne'
  have pL := ((hK.inter_right hL).image continuous_fst).isClosed
  have pR := ((hK.inter_right hR).image continuous_fst).isClosed
  have covered : Prod.fst '' K ⊆ Prod.fst '' (K ∩ L) ∪ Prod.fst '' (K ∩ R) := by
    rintro _ ⟨u,hu,rfl⟩
    rcases hcov hu with h | h
    · exact Or.inl ⟨u,⟨hu,h⟩,rfl⟩
    · exact Or.inr ⟨u,⟨hu,h⟩,rfl⟩
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv⟩ := hne'
  obtain ⟨x,_,hx,hx'⟩ := isPreconnected_closed_iff.mp hbase _ _ pL pR covered
    ⟨u.1,⟨u,hu.1,rfl⟩,u,hu,rfl⟩ ⟨v.1,⟨v,hv.1,rfl⟩,v,hv,rfl⟩
  obtain ⟨⟨a,b⟩,hab,he⟩ := hx
  obtain ⟨⟨c,d⟩,hcd,hg⟩ := hx'
  change a = x at he
  change c = x at hg
  subst a
  subst c
  have hcont : Continuous (fun y : Y => (x,y)) := continuous_const.prodMk continuous_id
  obtain ⟨y,hy,hyL,hyR⟩ := isPreconnected_closed_iff.mp (hvert x) _ _
    (hL.preimage hcont) (hR.preimage hcont) (fun _ h => hcov h)
    ⟨b,hab⟩ ⟨d,hcd⟩
  exact ⟨(x,y),hy,hyL,hyR⟩

theorem compact_continuous_cut {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {f : X → Y} {T : Set Y}
    (hk : IsCompact K) (hf : ContinuousOn f K) (ht : IsClosed T) :
    IsCompact (K ∩ f ⁻¹' T) := by
  have hg : IsCompact ((fun x => (x,f x)) '' K) :=
    hk.image_of_continuousOn (continuousOn_id.prodMk hf)
  have he : K ∩ f ⁻¹' T =
      Prod.fst '' (((fun x => (x,f x)) '' K) ∩ Prod.snd ⁻¹' T) := by
    ext x
    constructor
    · rintro ⟨hx,hf'⟩
      exact ⟨(x,f x),⟨⟨x,hx,rfl⟩,hf'⟩,rfl⟩
    · rintro ⟨u,⟨⟨v,hv,rfl⟩,ht'⟩,rfl⟩
      exact ⟨hv,ht'⟩
  rw [he]
  exact (hg.inter_right (ht.preimage continuous_snd)).image continuous_fst

end QuantumCommon
