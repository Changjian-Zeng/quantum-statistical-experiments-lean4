import LpiEffSplit

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

omit [DecidableEq D] in
theorem eff_map_eq (s : Finset (Fin u)) (e : Fin n ≃ s) (t : Finset (Fin n))
    (x y : Fin u → D) :
    ((∀ j ∉ s, x j = y j) ∧ (∀ j ∉ t, x (slotIndex s e j) = y (slotIndex s e j))) ↔
      ∀ j ∉ t.map (slotIndex s e), x j = y j := by
  constructor
  · rintro ⟨ha,hb⟩ j hj
    by_cases h : j ∈ s
    · obtain ⟨k,hk⟩ := e.surjective ⟨j,h⟩
      have h' : slotIndex s e k = j := congrArg Subtype.val hk
      rw [← h']
      exact hb k (fun ht => hj (Finset.mem_map.mpr ⟨k,ht,h'⟩))
    exact ha j h
  intro h
  constructor
  · intro j hj
    apply h
    rintro k
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp k
    exact hj (e i).property
  intro i hi
  exact h _ (by simpa using hi)

theorem eff_lift_term {B : ∀ n, Sq (Fin n → D)} (hs : ∀ j, SlotSymm (B j))
    (s : Finset (Fin u)) (e : Fin n ≃ s) (t : Finset (Fin n)) :
    effLift s e (localTerm B t) = localTerm B (t.map (slotIndex s e)) := by
  let f := slotIndex s e
  let d := (localSort t).trans (Finset.equivMap f t)
  rw [← eff_lift_symm _ d hs]
  change effLift s e (effLift t (localSort t) (B t.card)) = _
  ext x y
  rw [eff_lift_apply,eff_lift_apply,eff_lift_apply]
  simp only [Function.comp_apply,← ite_and,eff_map_eq]
  rfl

def effFull (p : Equiv.Perm (Fin u)) : Fin u ≃ (univ : Finset (Fin u)) where
  toFun i := ⟨p i,mem_univ _⟩
  invFun i := p.symm i.val
  left_inv _ := p.symm_apply_apply _
  right_inv _ := Subtype.ext (p.apply_symm_apply _)

theorem eff_lift_univ (p : Equiv.Perm (Fin u)) (A : Sq (Fin u → D)) :
    effLift (univ : Finset (Fin u)) (effFull p) A =
      A.submatrix (fun x => x ∘ p) (fun y => y ∘ p) := by
  ext x y
  simp only [eff_lift_apply,mem_univ,not_true_eq_false,IsEmpty.forall_iff,
    implies_true,ite_true,submatrix_apply]
  rfl

theorem eff_map_sum {M : Type} [AddCommMonoid M] (s : Finset (Fin u)) (e : Fin n ≃ s)
    (f : Finset (Fin u) → M) :
    ∑ t : Finset (Fin n), f (t.map (slotIndex s e)) = ∑ t ∈ s.powerset, f t := by
  apply Finset.sum_bij (fun t _ => t.map (slotIndex s e))
  · intro t _
    rw [mem_powerset]
    exact (Finset.map_subset_map.mpr (subset_univ t)).trans (eff_split_map s e).le
  · exact fun _ _ _ _ h => Finset.map_injective _ h
  · intro b hb
    rw [mem_powerset,← eff_split_map s e,Finset.subset_map_iff] at hb
    obtain ⟨t,_,ht⟩ := hb
    exact ⟨t,mem_univ _,ht.symm⟩
  exact fun _ _ => rfl

theorem eff_lift_local {B : ∀ n, Sq (Fin n → D)} (hs : ∀ j, SlotSymm (B j))
    (s : Finset (Fin u)) (e : Fin n ≃ s) :
    effLift s e (localSum B n) = ∑ t ∈ s.powerset, localTerm B t := by
  rw [localSum,eff_lift_sum]
  simp_rw [eff_lift_term hs]
  exact eff_map_sum s e _

end LocalPolynomialInterpolation
