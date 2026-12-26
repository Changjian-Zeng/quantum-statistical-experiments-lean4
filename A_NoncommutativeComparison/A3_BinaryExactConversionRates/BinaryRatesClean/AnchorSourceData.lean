import AnchorSource
import AnchorFixedCancelLift

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

open scoped NNReal
open Filter Topology

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]
    {ν : A →ₐ[ℝ] ℝ} {f : B →+* A} {R : B → B → Prop} {u : ℝ → B} {x y : B}

theorem source_data (d : SourceFrame ν f R u) :
    ShiftData ν (Set.range f) (sourceCone ν f R) (sourceUnit d) (fun t => f (u t)) := by
  have span (a : A) : ∃ p ∈ Set.range f, ∃ q ∈ Set.range f, a = p - q := by
    obtain ⟨x,y,e⟩ := d.span a
    exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,e⟩
  have sc (t : ℝ) : f (u t) ∈ Set.range f := ⟨_,rfl⟩
  have norm : ∀ z ∈ Set.range f, z ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ Brackets ν (sourceCone ν f R) (fun t => f (u t)) (c • z) := by
    rintro _ ⟨z,rfl⟩ h
    have nz : z ≠ 0 := fun eq => h (eq.symm ▸ map_zero f)
    obtain ⟨c,hc,hz⟩ := d.norm z nz
    exact ⟨c,hc,by rw [← d.scale]; exact source_boxes d hz⟩
  refine ⟨?_,source_mult d,span,source_shift d,sc,norm⟩
  apply bound_of_tests (source_mult d) (source_shift d) sc span norm _ _ (source_proper d)
  · obtain ⟨c,h,_⟩ := d.ord.reserve 2 1 (by norm_num) one_pos
    refine ⟨c,?_⟩
    simpa only [map_add,map_one,d.scale] using source_valid d h
  · obtain ⟨c,_,h⟩ := d.ord.reserve 1 1 one_pos one_pos
    refine ⟨c,?_⟩
    simpa only [map_add,map_one,d.scale] using source_valid d h
  · rintro v w ⟨a,b,p,h⟩ ⟨x,y,q,g⟩
    refine ⟨_,_,d.ord.add p q,?_⟩
    change v.val + w.val = _
    rw [h,g,map_add,map_add]
    abel
  · rintro c v hc ⟨a,b,p,h⟩
    refine ⟨_,_,d.ord.scale p c.toNNReal,?_⟩
    change c • v.val = _
    rw [h,d.scale,d.scale,Real.coe_toNNReal _ hc,smul_sub]

theorem source_above (d : SourceFrame ν f R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y) {r t : ℝ}
    (h : r ∈ upperBounds (anchorSlopes ν (Set.range f) (sourceCone ν f R) (sourceUnit d)
      (fun t => f (u t)) (f x) (f y))) (ht : r < t) :
    ∀ᶠ n : ℕ in atTop, R (x^n) (u ((n:ℝ)*t) * y^n) := by
  obtain ⟨s,hs,hst⟩ := exists_between ht
  have nx := bracket_anchor (source_shift d) (source_boxes d hx)
  have ny := bracket_anchor (source_shift d) (source_boxes d hy)
  have p := powers_strict (source_data d) ⟨x,rfl⟩ ⟨y,rfl⟩ nx ny h hs
  exact d.ord.powers hx hy d.norm d.kernel (ν:=ν) (Set.Subset.refl _) p hst

end AnchorRates
#print axioms AnchorRates.source_data
#print axioms AnchorRates.source_above

