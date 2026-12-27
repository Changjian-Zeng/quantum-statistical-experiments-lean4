import NcFloorAtom

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D U Q R : Type} [Fintype U] [Fintype Q] [Fintype R]
  [DecidableEq U] [DecidableEq Q] [DecidableEq R] {m : ℕ}
  {γ : ℝ} {C W : Sq ((U ⊕ Q) × (U ⊕ Q))}

omit [Fintype R] [DecidableEq R] in
theorem floor_choi_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Super m D R Unit) :
    FloorChoi (∑ i, c i • a i) = ∑ i, c i • FloorChoi (a i) := by
  ext x y
  simp only [Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply]

omit [Fintype R] in
theorem floor_decomp {ι : Type} [Fintype ι] (Q : Type) [Fintype Q] [DecidableEq Q]
    (h : U) (c : ι → ℂ) (a : ι → Atom m U R Unit) :
    FloorChoi (ExtendSlots (LiftSlot Q h) (∑ i, c i • AtomMat (a i))) =
      ∑ i, c i • FloorChoi (ExtendSlots (LiftSlot Q h) (AtomMat (a i))) := by
  have he : ExtendSlots (LiftSlot Q h) (∑ i, c i • AtomMat (a i)) =
      ∑ i, c i • ExtendSlots (LiftSlot Q h) (AtomMat (a i)) := by
    let L := ExtendMap m R Unit (LiftSlot Q h)
    change L _ = ∑ i, c i • L (AtomMat (a i))
    rw [map_sum]
    simp only [map_smul]
  rw [he,floor_choi_sum]

theorem floor_lift_support (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (T : Super m U R Unit) :
    FloorSupport m U Q R * FloorChoi (ExtendSlots (LiftSlot Q h) T) * FloorSupport m U Q R =
      FloorChoi (ExtendSlots (LiftSlot Q h) T) := by
  obtain ⟨_,ι,_,c,a,rfl,_⟩ := decomp_exists 1 T
  rw [floor_decomp,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun M => c i • M) (floor_atom_support Q h (a i))

theorem FloorFactor.estimate
    (f : FloorFactor (FloorK U Q) (choiOnPairs (FloorMap U Q γ)) (FloorMu (U ⊕ Q) γ) C W)
    (h : U) (hg : 0 < γ) (hg' : γ ≤ 1/2) (T : Super m U R Unit) :
    ‖FloorScale m R W * FloorChoi (ExtendSlots (LiftSlot Q h) T) * (FloorScale m R W)ᴴ‖ ≤
      ((1-γ)⁻¹)^m * Nu (FloorRate (U ⊕ Q) γ) T := by
  have hp : 0 < 1-γ := by linarith
  apply le_mul_nu (by positivity)
  rintro _ ⟨ι,_,c,a,rfl,rfl⟩
  rw [floor_decomp,Matrix.mul_sum,Matrix.sum_mul,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (f.atom h hg hg' (a i)) (norm_nonneg _)

end NoncommutingTargetRates
