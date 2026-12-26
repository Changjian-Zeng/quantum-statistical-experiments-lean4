import UseExchange
import Mathlib.Algebra.Star.Subalgebra

/-! The algebra of matrices invariant under simultaneous permutations
of tensor factors admits a dimension bound by joint histograms. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def arcOrbit (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    StarSubalgebra ℂ (Sq (Fin n → I)) where
  carrier := {M | ∀ σ : Equiv.Perm (Fin n), ∀ x y, M (x ∘ σ) (y ∘ σ) = M x y}
  add_mem' := by
    intro A B ha hb σ x y
    rw [Matrix.add_apply,ha σ x y,hb σ x y,Matrix.add_apply]
  mul_mem' := by
    intro A B ha hb σ x y
    let e := Equiv.arrowCongr σ.symm (Equiv.refl I)
    rw [Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    change A (x ∘ σ) (z ∘ σ) * B (z ∘ σ) (y ∘ σ) = _
    rw [ha,hb]
  algebraMap_mem' := by
    intro c σ x y
    have e : x ∘ σ = y ∘ σ ↔ x = y :=
      (Equiv.arrowCongr σ.symm (Equiv.refl I)).injective.eq_iff
    simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,e]
  star_mem' := by
    intro A h σ x y
    simp only [Matrix.star_eq_conjTranspose,conjTranspose_apply,h σ y x]

theorem arcOrbit_tensor (A : Sq I) (n : ℕ) :
    tensorPowerMat A n ∈ arcOrbit I n := by
  intro σ x y
  exact Equiv.prod_comp σ (fun i => A (x i) (y i))

omit [Fintype I] in
def arcOrbitCount (p : (Fin n → I) × (Fin n → I)) (e : I × I) : Fin (n+1) :=
  ⟨Fintype.card {i : Fin n // (p.1 i,p.2 i) = e}, by
    have h := Fintype.card_subtype_le (fun i : Fin n => (p.1 i,p.2 i) = e)
    rw [Fintype.card_fin] at h
    exact Nat.lt_succ_of_le h⟩

omit [Fintype I] in
theorem arcOrbit_perm {p q : (Fin n → I) × (Fin n → I)} (h : arcOrbitCount p = arcOrbitCount q) :
    ∃ σ : Equiv.Perm (Fin n), q.1 ∘ σ = p.1 ∧ q.2 ∘ σ = p.2 := by
  let f := fun i => (p.1 i,p.2 i)
  let g := fun i => (q.1 i,q.2 i)
  let e : ∀ a : I × I, {i // f i = a} ≃ {i // g i = a} :=
    fun a => Fintype.equivOfCardEq (congrArg Fin.val (congrFun h a))
  refine ⟨Equiv.ofFiberEquiv e,?_,?_⟩
  · exact funext fun i => congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · exact funext fun i => congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

theorem arcOrbit_entry {M : Sq (Fin n → I)} (hm : M ∈ arcOrbit I n)
    {p q : (Fin n → I) × (Fin n → I)} (h : arcOrbitCount p = arcOrbitCount q) :
    M p.1 p.2 = M q.1 q.2 := by
  obtain ⟨σ,hx,hy⟩ := arcOrbit_perm h
  rw [← hx,← hy,hm]

theorem arcOrbit_finrank (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Module.finrank ℂ (arcOrbit I n) ≤ (n+1)^(Fintype.card I ^ 2) := by
  classical
  let k := arcOrbitCount (I := I) (n := n)
  let r := fun z : Set.range k => z.property.choose
  have hr (z : Set.range k) : k (r z) = z.val := z.property.choose_spec
  let L : (arcOrbit I n) →ₗ[ℂ] (Set.range k → ℂ) :=
    { toFun := fun M z => M.val (r z).1 (r z).2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    intro A B h
    apply Subtype.ext
    ext x y : 1
    let z : Set.range k := ⟨k (x,y),⟨(x,y),rfl⟩⟩
    exact (arcOrbit_entry A.property (p := r z) (q := (x,y)) (hr z)).symm.trans
      ((congrFun h z).trans (arcOrbit_entry B.property (p := r z) (q := (x,y)) (hr z)))
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans ?_
  rw [Module.finrank_pi]
  refine (Fintype.card_subtype_le (fun z => z ∈ Set.range k)).trans ?_
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,sq]

end QuantumCommon
