import QuantumSpectral.MeetRestrictSpectrum

noncomputable section
namespace QuantumSpectral
open Set Matrix
open scoped Matrix.Norms.Frobenius

variable {d : ℕ} (E : Set (Space d)) [CompactSpace ↥E]

def meetPolyRing : Subalgebra ℂ C(↥E,ℂ) where
  carrier := {f | ∃ p : Space d → ℂ, Poly p ∧ ∀ Y : ↥E, f Y = p Y.val}
  add_mem' := by
    rintro f g ⟨p,hp,f'⟩ ⟨q,hq,g'⟩
    exact ⟨_,hp.add hq, fun Y => by simp only [ContinuousMap.add_apply,f',g']⟩
  mul_mem' := by
    rintro f g ⟨p,hp,f'⟩ ⟨q,hq,g'⟩
    exact ⟨_,hp.mul hq, fun Y => by simp only [ContinuousMap.mul_apply,f',g']⟩
  zero_mem' := ⟨_,Poly.const 0,fun _ => rfl⟩
  one_mem' := ⟨_,Poly.const 1,fun _ => rfl⟩
  algebraMap_mem' x := ⟨_,Poly.const x,fun _ => rfl⟩

abbrev MeetAlg := ↥(meetPolyRing E).topologicalClosure

def meetPolyMap {p : Space d → ℂ} (hp : Poly p) : MeetAlg E :=
  ⟨⟨fun x => p x.val, hp.cont.comp continuous_subtype_val⟩,
    (meetPolyRing E).le_topologicalClosure ⟨p,hp,fun _ => rfl⟩⟩

def meetVanish (R : Space d) : Set C(↥E,ℂ) :=
  {f | ∃ p : Space d → ℂ, Poly p ∧ (∀ Y, R * Y = Y → p Y = 0) ∧
    ∀ Y : ↥E, f Y = p Y.val}

instance meetAlgComplete : CompleteSpace (MeetAlg E) :=
  (meetPolyRing E).isClosed_topologicalClosure.completeSpace_coe

def meetIdeal (R : Space d) : Ideal (MeetAlg E) where
  carrier := {f | f.val ∈ closure (meetVanish E R)}
  zero_mem' := subset_closure ⟨_,Poly.const 0,fun _ _ => rfl,fun _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    change f.val + g.val ∈ closure (meetVanish E R)
    rw [← closure_closure]
    refine map_mem_closure (f := fun x => x + g.val) (continuous_id.add continuous_const) hf ?_
    rintro u ⟨p,hp,zp,fp⟩
    refine map_mem_closure (f := fun y => u + y) (continuous_const.add continuous_id) hg ?_
    rintro v ⟨q,hq,zq,fq⟩
    exact ⟨_,hp.add hq, fun Y hY => by simp [zp _ hY,zq _ hY],
      fun Y => by simp only [ContinuousMap.add_apply,fp,fq]⟩
  smul_mem' := by
    intro f g hg
    change f.val * g.val ∈ closure (meetVanish E R)
    rw [← closure_closure]
    have hf : f.val ∈ closure (meetPolyRing E : Set C(↥E,ℂ)) := f.property
    refine map_mem_closure (f := fun x => x * g.val) (continuous_id.mul continuous_const) hf ?_
    rintro u ⟨p,hp,fp⟩
    refine map_mem_closure (f := fun y => u * y) (continuous_const.mul continuous_id) hg ?_
    rintro v ⟨q,hq,zq,fq⟩
    exact ⟨_,hp.mul hq, fun Y hY => by simp [zq _ hY],
      fun Y => by simp only [ContinuousMap.mul_apply,fp,fq]⟩

theorem meetIdeal_closed (R : Space d) : IsClosed (meetIdeal E R : Set (MeetAlg E)) :=
  isClosed_closure.preimage continuous_subtype_val

variable {E}
def meetCharacter (φ : MeetAlg E →ₐ[ℂ] ℂ) : Space d :=
  of fun i j => φ (meetPolyMap E (Poly.entry i j))

theorem meetCharacter_poly (φ : MeetAlg E →ₐ[ℂ] ℂ) {p : Space d → ℂ} (hp : Poly p) :
    φ (meetPolyMap E hp) = p (meetCharacter φ) := by
  induction hp with
  | const c => exact φ.commutes c
  | entry i j => rfl
  | add hf hg ihf ihg =>
    dsimp only
    rw [← ihf,← ihg, ← map_add]
    rfl
  | mul hf hg ihf ihg =>
    dsimp only
    rw [← ihf,← ihg, ← map_mul]
    rfl

theorem meetCharacter_hull [Nonempty ↥E] (φ : MeetAlg E →ₐ[ℂ] ℂ) :
    meetCharacter φ ∈ hull E := by
  intro p hp b hb
  obtain ⟨Y,hY⟩ := Classical.choice (inferInstance : Nonempty ↥E)
  rw [← meetCharacter_poly φ hp]
  refine (spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ _)).trans ?_
  exact ((meetPolyMap E hp).val.norm_le ((norm_nonneg _).trans (hb _ hY))).mpr
    (fun Z => hb _ Z.property)

theorem meetCharacter_fixed (R : Space d) (φ : MeetAlg E →ₐ[ℂ] ℂ)
    (h : ∀ f ∈ meetIdeal E R, φ f = 0) : R * meetCharacter φ = meetCharacter φ := by
  ext i j
  have hp : Poly (fun Y => (R * Y) i j - Y i j) := by
    simp only [Matrix.mul_apply]
    apply Poly.sub _ (Poly.entry i j)
    apply poly_sum
    intro k
    exact (Poly.const _).mul (Poly.entry k j)
  have hi : meetPolyMap E hp ∈ meetIdeal E R :=
    subset_closure ⟨_,hp,fun Y hY => by rw [hY,sub_self],fun _ => rfl⟩
  have t := h _ hi
  rw [meetCharacter_poly] at t
  exact sub_eq_zero.mp t

end QuantumSpectral

#print axioms QuantumSpectral.meetPolyRing
#print axioms QuantumSpectral.MeetAlg
#print axioms QuantumSpectral.meetPolyMap
#print axioms QuantumSpectral.meetVanish
#print axioms QuantumSpectral.meetAlgComplete
#print axioms QuantumSpectral.meetIdeal
#print axioms QuantumSpectral.meetIdeal_closed
#print axioms QuantumSpectral.meetCharacter
#print axioms QuantumSpectral.meetCharacter_poly
#print axioms QuantumSpectral.meetCharacter_hull
#print axioms QuantumSpectral.meetCharacter_fixed
