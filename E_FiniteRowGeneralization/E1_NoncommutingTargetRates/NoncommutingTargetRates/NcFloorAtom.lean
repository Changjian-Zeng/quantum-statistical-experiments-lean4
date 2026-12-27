import NcFloorLetter

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

scoped notation "FloorScale" => (fun (m : ℕ) (R : Type) [DecidableEq R] {D : Type} (W : Sq D) =>
  tensorPowerMat W m ⊗ₖ (1:Sq R))

variable {U Q R : Type} [Fintype U] [Fintype Q] [Fintype R]
  [DecidableEq U] [DecidableEq Q] [DecidableEq R] {m : ℕ}
  {γ : ℝ} {C W : Sq ((U ⊕ Q) × (U ⊕ Q))}

omit [Fintype R] in
theorem floor_atom_choi (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (a : Atom m U R Unit) :
    FloorChoi (ExtendSlots (LiftSlot Q h) (AtomMat a)) =
    FloorTensor (fun i => SlotChoi (LiftSlot Q h (LetterMat (a.1 i))))
      (single a.2.2.1 a.2.2.2 (1:ℂ)) := by
  rw [extend_tensor,floor_shuffle_tensor]
  have he : Matrix.of (fun i j => single a.2.1 a.2.2 (1:ℂ) ((),()) (i,j)) =
      single a.2.2.1 a.2.2.2 (1:ℂ) := by
    ext i j
    simp [single_apply,eq_comm,Prod.ext_iff]
  rw [he]

theorem floor_tensor_sandwich {D : Type} [Fintype D] (X Y : Sq D) (A : Fin m → Sq D) (B : Sq R) :
    FloorScale m R X * FloorTensor A B * FloorScale m R Y =
    FloorTensor (fun i => X * A i * Y) B := by
  have he (Z : Sq D) : FloorScale m R Z = FloorTensor (fun _ : Fin m => Z) (1:Sq R) :=
    (floor_tensor_const Z _ m).symm
  rw [he X,he Y,floor_tensor_mul,floor_tensor_mul,Matrix.one_mul,Matrix.mul_one]

omit [Fintype R] in
theorem floor_scale_star {D : Type} (X : Sq D) (m : ℕ) (R : Type) [DecidableEq R] :
    (FloorScale m R X)ᴴ = FloorScale m R Xᴴ := by
  rw [conjTranspose_kronecker,tensorPowerMat_conjTranspose,conjTranspose_one]

theorem FloorFactor.atom
    (f : FloorFactor (FloorK U Q) (choiOnPairs (FloorMap U Q γ)) (FloorMu (U ⊕ Q) γ) C W)
    (h : U) (hg : 0 < γ) (hg' : γ ≤ 1/2) (a : Atom m U R Unit) :
    ‖FloorScale m R W * FloorChoi (ExtendSlots (LiftSlot Q h) (AtomMat a)) *
      (FloorScale m R W)ᴴ‖ ≤ ((1-γ)⁻¹)^m * AtomWeight (FloorRate (U ⊕ Q) γ) a := by
  rw [floor_atom_choi,floor_scale_star,floor_tensor_sandwich]
  have hn := floor_tensor_norm
    (fun i => W * SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) * Wᴴ)
    _ (fun i => (1-γ)⁻¹ * LetterWeight (FloorRate (U ⊕ Q) γ) (a.1 i))
    (fun i => f.letter h hg hg' (a.1 i)) (floor_single_norm a.2.2.1 a.2.2.2)
  rw [one_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hn
  exact hn

theorem floor_slot_lift (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (A : Sq (U × U)) :
    SlotChoi (LiftSlot Q h A) = choiOnPairs (LiftMap Q h (GridMap A)) := rfl

theorem floor_atom_support (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (a : Atom m U R Unit) :
    let H := FloorSupport m U Q R
    let A := FloorChoi (ExtendSlots (LiftSlot Q h) (AtomMat a))
    H * A * H = A := by
  have he (i : Fin m) :
      FloorK U Q * SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) * FloorK U Q =
      SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) := by
    have hs := lift_choi_support Q h (GridMap (LetterMat (a.1 i)))
    rw [floor_slot_lift,hs.1,hs.2]
  have ht :
      FloorScale m R (FloorK U Q) * FloorChoi (ExtendSlots (LiftSlot Q h) (AtomMat a)) *
        FloorScale m R (FloorK U Q) = FloorChoi (ExtendSlots (LiftSlot Q h) (AtomMat a)) := by
    rw [floor_atom_choi,floor_tensor_sandwich,funext he]
  exact ht

end NoncommutingTargetRates
