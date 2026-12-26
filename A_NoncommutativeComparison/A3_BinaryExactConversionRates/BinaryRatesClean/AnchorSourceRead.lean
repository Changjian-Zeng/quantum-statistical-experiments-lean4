import AnchorSource

noncomputable section
namespace AnchorRates
open Set
open scoped NNReal
set_option maxHeartbeats 1400000

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]
    {ν : A →ₐ[ℝ] ℝ} {f : B →+* A} {R : B → B → Prop} {u : ℝ → B} {μ : B →+* ℝ}

def sourceSlopes (μ : B →+* ℝ) (R : B → B → Prop) (u : ℝ → B) (x y : B) : Set ℝ :=
  {r | (∃ σ : B →+* ℝ, (∀ a, 0 ≤ σ a) ∧
         (∀ (c : ℝ≥0) (a : B), σ (c • a) = (c:ℝ) * σ a) ∧
         ((1 < σ (u 1) ∧ ∀ a b, R a b → σ a ≤ σ b) ∨
          (σ (u 1) < 1 ∧ ∀ a b, R a b → σ b ≤ σ a)) ∧
         r = (Real.log (σ x) - Real.log (σ y)) / Real.log (σ (u 1))) ∨
       (∃ D : B →+ ℝ, D (u 1) = 1 ∧
         (∀ (c : ℝ≥0) (a : B), D (c • a) = (c:ℝ) * D a) ∧
         (∀ a b, D (a*b) = μ a * D b + D a * μ b) ∧
         (∀ a b, R a b → D a ≤ D b) ∧ r = D x - D y)}

theorem source_restrict (d : SourceFrame ν f R u) (eq : ∀ a, ν (f a) = μ a) (x y : B) :
    anchorSlopes ν (Set.range f) (sourceCone ν f R) (sourceUnit d)
      (fun t => f (u t)) (f x) (f y) ⊆ sourceSlopes μ R u x y := by
  rintro r (⟨ρ,h,g,e⟩|⟨D,p,hd,h,e⟩)
  · let σ := ρ.toRingHom.comp f
    refine Or.inl ⟨σ,fun a => h _ ⟨a,rfl⟩,?_,?_,e⟩
    · intro c a
      change ρ (f (c • a)) = (c:ℝ) * ρ (f a)
      rw [d.scale,map_smul,smul_eq_mul]
    rcases g with ⟨q,v⟩|⟨q,v⟩
    · change 0 < ρ (f (u 1) - 1) at q
      rw [map_sub,map_one,sub_pos] at q
      refine Or.inl ⟨q,fun a b hab => ?_⟩
      obtain ⟨w,hw,ew⟩ := source_valid d hab
      have k := v w hw
      rw [ew,map_sub,sub_nonneg] at k
      exact k
    · change ρ (f (u 1) - 1) < 0 at q
      rw [map_sub,map_one,sub_neg] at q
      refine Or.inr ⟨q,fun a b hab => ?_⟩
      obtain ⟨w,hw,ew⟩ := source_valid d hab
      have k := v w hw
      rw [ew,map_sub,sub_nonpos] at k
      exact k
  · let T := D.toAddMonoidHom.comp f.toAddMonoidHom
    refine Or.inr ⟨T,?_,?_,?_,?_,e⟩
    · exact (shift_derivative (source_shift d) D p hd h 1)
    · intro c a
      change D (f (c • a)) = (c:ℝ) * D (f a)
      rw [d.scale,map_smul,smul_eq_mul]
    · intro a b
      change D (f (a*b)) = μ a * D (f b) + D (f a) * μ b
      rw [map_mul f,hd,eq,eq]
    · intro a b hab
      obtain ⟨w,hw,ew⟩ := source_valid d hab
      have k := h w hw
      rw [ew,map_sub,sub_nonneg] at k
      exact k

end AnchorRates
#print axioms AnchorRates.sourceSlopes
#print axioms AnchorRates.source_restrict