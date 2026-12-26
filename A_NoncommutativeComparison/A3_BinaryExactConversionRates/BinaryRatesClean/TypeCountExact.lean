import PeakConclusion

noncomputable section
namespace RayForms
open CongruentForms
set_option maxHeartbeats 750000

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def typeOrbit (t : ↥(typeSet D n)) (σ : Equiv.Perm (Fin n)) :
    {w : Fin n → D // wordType w = t.val} :=
  ⟨reprWord t ∘ σ,(wordType_perm σ _).trans (repr_type t)⟩

def typeOrbitFiber (t : ↥(typeSet D n)) (w : {w : Fin n → D // wordType w = t.val}) :
    {σ // typeOrbit t σ = w} ≃
      (∀ i : D, {k // w.val k = i} ≃ {k // reprWord t k = i}) where
  toFun f i := f.val.subtypeEquiv fun k => by
    change w.val k = i ↔ reprWord t (f.val k) = i
    have e : reprWord t ∘ f.val = w.val := congrArg Subtype.val f.property
    rw [← congrFun e k]
    rfl
  invFun a := ⟨((Equiv.sigmaFiberEquiv w.val).symm.trans (Equiv.sigmaCongrRight a)).trans
    (Equiv.sigmaFiberEquiv (reprWord t)),Subtype.ext (funext fun k =>
      (a (w.val k) ⟨k,rfl⟩).property)⟩
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro k
    rfl
  right_inv a := by
    funext i
    apply Equiv.ext
    rintro ⟨k,hk⟩
    subst i
    apply Subtype.ext
    rfl

theorem type_orbit_card (t : ↥(typeSet D n)) (w : {w : Fin n → D // wordType w = t.val}) :
    Fintype.card {σ // typeOrbit t σ = w} = ∏ i, (t.val i).factorial := by
  classical
  rw [Fintype.card_congr (typeOrbitFiber t w),Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : {k // w.val k = i} ≃ Fin (t.val i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_fin]
    exact congrFun w.property i)
  have p : Fintype.card ({k // w.val k = i} ≃ {k // reprWord t k = i}) =
      Fintype.card (Equiv.Perm (Fin (t.val i))) :=
    Fintype.card_congr (Equiv.equivCongr e (placeFiber t i).symm)
  rw [p,Fintype.card_perm,Fintype.card_fin]

theorem multiplicity_factorial (t : ↥(typeSet D n)) :
    multiplicity n t.val * (∏ i, (t.val i).factorial) = n.factorial := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (typeOrbit t))
  rw [Fintype.card_sigma,Fintype.card_perm,Fintype.card_fin] at h
  simp only [type_orbit_card,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  rw [Fintype.card_subtype] at h
  exact h

end RayForms
#print axioms RayForms.typeOrbit
#print axioms RayForms.typeOrbitFiber
#print axioms RayForms.type_orbit_card
#print axioms RayForms.multiplicity_factorial
