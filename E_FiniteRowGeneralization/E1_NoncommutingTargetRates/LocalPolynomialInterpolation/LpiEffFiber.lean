import LpiEffMap

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

variable [Fintype D] {B : ∀ n, Sq (Fin n → D)}

omit [Fintype D] in
theorem eff_local_symm (hs : ∀ j, SlotSymm (B j)) (u : ℕ) : SlotSymm (localSum B u) := by
  intro x y p
  have h := eff_lift_local hs univ (effFull p)
  rw [eff_lift_univ,Finset.powerset_univ] at h
  exact congrArg (fun A => A x y) h

def effFiber (B : ∀ n, Sq (Fin n → D)) (r : Finset (Fin u)) : Sq (Fin u → D) :=
  ∑ s ∈ r.powerset, ∑ t ∈ r.powerset,
    if s ∪ t = r then (localTerm B s)ᴴ * localTerm B t else 0

def effCoeff (B : ∀ n, Sq (Fin n → D)) (q : ℕ) : Sq (Fin q → D) :=
  effFiber B univ

theorem eff_lift_coeff (hs : ∀ j, SlotSymm (B j)) (r : Finset (Fin u)) (e : Fin n ≃ r) :
    effLift r e (effCoeff B n) = effFiber B r := by
  unfold effCoeff effFiber
  rw [Finset.powerset_univ,eff_lift_sum,← eff_map_sum r e]
  apply Finset.sum_congr rfl
  intro s _
  rw [eff_lift_sum,← eff_map_sum r e]
  apply Finset.sum_congr rfl
  intro t _
  have h : s.map (slotIndex r e) ∪ t.map (slotIndex r e) = r ↔ s ∪ t = univ := by
    rw [← Finset.map_union]
    rw [← (Finset.map_injective (slotIndex r e)).eq_iff (a := s ∪ t) (b := univ),eff_split_map]
  simp only [h]
  split
  · rw [eff_lift_mul,eff_lift_star,eff_lift_term hs,eff_lift_term hs]
  exact eff_lift_zero _ _

theorem eff_coeff_symm (hs : ∀ j, SlotSymm (B j)) (u : ℕ) : SlotSymm (effCoeff B u) := by
  intro x y p
  have h := eff_lift_coeff hs univ (effFull p)
  rw [eff_lift_univ] at h
  exact congrArg (fun A => A x y) h

theorem eff_fiber_all (B : ∀ n, Sq (Fin n → D)) (r : Finset (Fin u)) :
    effFiber B r = ∑ s, ∑ t,
    if s ∪ t = r then (localTerm B s)ᴴ * localTerm B t else 0 := by
  unfold effFiber
  calc
    _ = ∑ s ∈ r.powerset, ∑ t,
      if s ∪ t = r then (localTerm B s)ᴴ * localTerm B t else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        exact ite_eq_right (fun h : s ∪ t = r => ht (mem_powerset.mpr (Finset.subset_union_right.trans h.le)))
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      exact Finset.sum_eq_zero (fun t _ => ite_eq_right
        (fun h : s ∪ t = r => hs (mem_powerset.mpr (Finset.subset_union_left.trans h.le))))

theorem eff_coeff_sum (hs : ∀ j, SlotSymm (B j)) (u : ℕ) :
    localSum (effCoeff B) u = (localSum B u)ᴴ * localSum B u := by
  have h (s : Finset (Fin u)) : localTerm (effCoeff B) s = effFiber B s :=
    eff_lift_coeff hs s (localSort s)
  unfold localSum
  simp_rw [h,eff_fiber_all]
  rw [Finset.sum_comm,Matrix.conjTranspose_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm,Matrix.mul_sum]
  simp

end LocalPolynomialInterpolation
