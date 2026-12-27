import NcFloorEstimate

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D U Q R : Type} [Fintype U] [Fintype Q] [Fintype R] [Fintype D]
  [DecidableEq U] [DecidableEq Q] [DecidableEq R] {m : ℕ} {γ : ℝ}

theorem floor_scale_mul (m : ℕ) (R : Type) [Fintype R] [DecidableEq R] (X Y : Sq D) :
    FloorScale m R X * FloorScale m R Y = FloorScale m R (X*Y) := by
  rw [← mul_kronecker_mul,Matrix.mul_one,tensorPowerMat_mul]

theorem floor_recover {P C W : Sq D} (he : C * W = P) (hs : Pᴴ = P)
    (F : Sq D) (hf : P*F*P = F) : C * (W * F * Wᴴ) * Cᴴ = F := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc,← conjTranspose_mul,he,hs,hf]

theorem floor_estimate (m : ℕ) (Q R : Type) [Fintype Q] [DecidableEq Q] [Fintype R]
    [DecidableEq R] (h : U) (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    ∃ C W : Sq (FloorIndex m (U ⊕ Q) R),
      C * Cᴴ = FloorChoi (FloorSuper m U Q R γ) ∧ C * W = FloorSupport m U Q R ∧
      ∀ T : Super m U R Unit, let F := FloorChoi (ExtendSlots (LiftSlot Q h) T)
        C * (W * F * Wᴴ) * Cᴴ = F ∧
        ‖W * F * Wᴴ‖ ≤ ((1-γ)⁻¹)^m * Nu (FloorRate (U ⊕ Q) γ) T := by
  let : Nonempty U := ⟨h⟩
  obtain ⟨C,W,f⟩ := floor_local_factor U Q hg hg'
  have he : FloorScale m R C * FloorScale m R W = FloorSupport m U Q R := by
    rw [floor_scale_mul,f.solve]
  refine ⟨FloorScale m R C,FloorScale m R W,?_,he,fun T => ?_⟩
  · rw [floor_scale_star,floor_scale_mul,f.root,floor_power]
  exact ⟨floor_recover he (floor_power_adj m U Q R) _ (floor_lift_support Q h T),
    f.estimate h hg hg' T⟩

theorem floor_relative (m : ℕ) (Q R : Type) [Fintype Q] [DecidableEq Q] [Fintype R]
    [DecidableEq R] (h : U) (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    ∃ C : Sq (FloorIndex m (U ⊕ Q) R), C * Cᴴ = FloorChoi (FloorSuper m U Q R γ) ∧
    ∀ T : Super m U R Unit, ∃ E : Sq (FloorIndex m (U ⊕ Q) R),
      FloorChoi (ExtendSlots (LiftSlot Q h) T) = C * E * Cᴴ ∧
      ‖E‖ ≤ ((1-γ)⁻¹)^m * Nu (FloorRate (U ⊕ Q) γ) T := by
  obtain ⟨C,W,hC,_,hf⟩ := floor_estimate m Q R h hg hg'
  exact ⟨C,hC,fun T => ⟨_,(hf T).1.symm,(hf T).2⟩⟩

end NoncommutingTargetRates
