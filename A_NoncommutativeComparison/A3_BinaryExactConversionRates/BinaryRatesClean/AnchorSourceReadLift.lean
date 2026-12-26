import AnchorSourceRead
import AnchorCompletionLift
import AnchorCompletionDeriv

noncomputable section
namespace AnchorRates
open Set
open scoped NNReal
set_option maxHeartbeats 1400000

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]
    {ν : A →ₐ[ℝ] ℝ} {f : B →+* A} {R : B → B → Prop} {u : ℝ → B} {μ : B →+* ℝ}

theorem source_extend (d : SourceFrame ν f R u) (eq : ∀ a, ν (f a) = μ a) (x y : B) :
    sourceSlopes μ R u x y ⊆ anchorSlopes ν (Set.range f) (sourceCone ν f R) (sourceUnit d)
      (fun t => f (u t)) (f x) (f y) := by
  rintro r (⟨σ,h,sc,g,e⟩|⟨D,p,sc,hd,h,e⟩)
  · obtain ⟨ρ,v⟩ := completion_lift f d.kernel d.span d.scale σ sc
    refine Or.inl ⟨ρ,?_,?_,?_⟩
    · rintro _ ⟨a,rfl⟩
      rw [v]
      exact h a
    · have q : ρ (sourceUnit d).val = σ (u 1) - 1 := by
        change ρ (f (u 1) - 1) = _
        rw [map_sub,v,map_one]
      rcases g with ⟨j,k⟩|⟨j,k⟩
      · refine Or.inl ⟨by rwa [q,sub_pos],?_⟩
        rintro w ⟨a,b,ab,ew⟩
        rw [ew,map_sub,v,v,sub_nonneg]
        exact k a b ab
      · refine Or.inr ⟨by rwa [q,sub_neg],?_⟩
        rintro w ⟨a,b,ab,ew⟩
        rw [ew,map_sub,v,v,sub_nonpos]
        exact k a b ab
    · simpa only [v] using e
  · obtain ⟨T,v,k⟩ := completion_deriv f d.kernel d.span d.scale μ ν eq D sc hd
    refine Or.inr ⟨T,?_,k,?_,?_⟩
    · have z : T 1 = 0 := by
        have a := k 1 1
        rw [one_mul,map_one ν,one_mul,mul_one] at a
        linarith only [a]
      change T (f (u 1) - 1) = 1
      rw [map_sub,v,p,z,sub_zero]
    · rintro w ⟨a,b,ab,ew⟩
      rw [ew,map_sub,v,v,sub_nonneg]
      exact h a b ab
    · simpa only [v] using e

theorem source_eq (d : SourceFrame ν f R u) (eq : ∀ a, ν (f a) = μ a) (x y : B) :
    anchorSlopes ν (Set.range f) (sourceCone ν f R) (sourceUnit d)
      (fun t => f (u t)) (f x) (f y) = sourceSlopes μ R u x y :=
  Set.Subset.antisymm (source_restrict d eq x y) (source_extend d eq x y)

end AnchorRates
#print axioms AnchorRates.source_extend
#print axioms AnchorRates.source_eq