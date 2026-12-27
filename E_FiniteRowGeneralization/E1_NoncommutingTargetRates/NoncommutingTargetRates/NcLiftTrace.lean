import NcAction

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

scoped notation "TrAt" => (fun {m : ℕ} {D I O : Type} [Fintype D] [Fintype O]
    (T : Super m D I O) (x : OpIndex m D I) =>
    ∑ i : Space m D O, T (Equiv.symm (opPair m D O) (i,i)) x)
scoped notation "PairDelta" => (fun {D : Type} [DecidableEq D] (x : D × D) =>
  (1 : Sq D) (Prod.fst x) (Prod.snd x))
scoped notation "TrPair" => (fun {m : ℕ} {D I : Type} [DecidableEq D] [DecidableEq I] [Fintype D] [Fintype I]
    (x : OpIndex m D I) =>
    Matrix.trace (Matrix.single (Prod.fst (opPair m D I x)) (Prod.snd (opPair m D I x)) (1:ℂ)))

omit [DecidableEq O] [Fintype I] in
theorem super_trace_at (F : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O)) (x : OpIndex m D I) :
    TrAt (SuperMat m D I O F) x = (F (single (opPair m D I x).1 (opPair m D I x).2 1)).trace := by
  dsimp only
  simp only [trace,Matrix.diag,of_apply,Equiv.apply_symm_apply]

omit [DecidableEq O] in
theorem trace_characterization (F : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O)) :
    (∀ A, (F A).trace = A.trace) ↔
    ∀ x, TrAt (SuperMat m D I O F) x = TrPair x := by
  constructor
  · intro h x
    rw [super_trace_at,h]
  intro h A
  have hx (x y : Space m D I) :
      (F (single x y 1)).trace = (single x y (1:ℂ)).trace := by
    specialize h ((opPair m D I).symm (x,y))
    rw [super_trace_at,Equiv.apply_symm_apply] at h
    exact h
  rw [← unit_expansion A]
  simp only [map_sum,map_smul,trace_sum,trace_smul,hx]

omit [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem tr_tensor [Fintype D] (F : Fin m → Sq (D × D)) (R : Matrix (O × O) (I × I) ℂ)
    (x : OpIndex m D I) :
    TrAt (SuperTensor F R) x =
      (∑ o : O, R (o,o) x.2) * ∏ j, ∑ a : D, F j (a,a) (x.1 j) := by
  change (∑ z : (Fin m → D) × O, R (z.2,z.2) x.2 * ∏ j, F j (z.1 j,z.1 j) (x.1 j)) = _
  simp only [Fintype.sum_prod_type,Fintype.prod_sum,sum_mul,mul_sum]

scoped notation "PullK" => (fun {U Q : Type} [DecidableEq U] [DecidableEq Q] [Fintype Q] (h : U)
    (x : (U ⊕ Q) × (U ⊕ Q)) (b : U × U) =>
    PullU h (Matrix.single (Prod.fst x) (Prod.snd x) (1:ℂ)) (Prod.fst b) (Prod.snd b))

theorem tr_lift_slot (h : U) (F : Sq (U × U)) (x : (U ⊕ Q) × (U ⊕ Q)) :
    (∑ v, LiftSlot Q h F (v,v) x) =
      ∑ b, (∑ u, F (u,u) b) * PullK h x b := by
  change (LiftMap Q h (GridMap F) (single x.1 x.2 1)).trace = _
  rw [lift_trace]
  simp only [trace,Matrix.diag,grid_apply,sum_mul]
  rw [sum_comm]

end NoncommutingTargetRates
