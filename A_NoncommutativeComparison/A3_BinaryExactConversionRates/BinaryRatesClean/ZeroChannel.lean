import CancelSum

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {s : ℝ} {X : Sq D} {W : Sq F}

theorem no_empty_channel [Nonempty D] [IsEmpty F] (Φ : CPTPMap D F) : False := by
  obtain ⟨i⟩ := ‹Nonempty D›
  have h := congrArg (fun A : Sq D => A i i) Φ.trace_preserving
  simp [Matrix.sum_apply,Matrix.mul_apply] at h

theorem no_cancel_empty [Nonempty D] {Φ : CPTPMap (D ⊕ F) F}
    (h : Full Φ (fromBlocks X 0 0 W) W s 0) (hs : 0 < s) (hu : s < 1) (hw : IsUnit W) :
    False := by
  let f : Empty ⊕ F ≃ F := Equiv.emptySum Empty F
  have e : W.submatrix f f = fromBlocks (0:Sq Empty) 0 0 W := by
    ext (i|i) (j|j) : 1
    · exact i.elim
    · exact i.elim
    · exact j.elim
    · rfl
  have a := h.move hu (Equiv.refl (D ⊕ F)) f
  rw [e] at a
  obtain ⟨Ψ,_⟩ := cancel_uniform (X := X) (Y := (0:Sq Empty)) a hs hu hw
  exact no_empty_channel Ψ

def emptyChannel (D F : Type) [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [IsEmpty D] : CPTPMap D F where
  krausLen := 0
  kraus := Fin.elim0
  trace_preserving := by
    ext i j : 1
    exact isEmptyElim i

theorem zero_gauge (D : Type) [Fintype D] [DecidableEq D] (hu : s < 1) :
    gauge s (0:Sq D) = 0 := by
  have hp := inv_pos.mpr (sub_pos.mpr hu)
  rw [JointGrid.gauge,← mass_step_pos Matrix.PosSemidef.zero hp,Matrix.zero_mul,Matrix.trace_zero,
    Complex.zero_re,Real.zero_rpow (one_div_pos.mpr hp).ne']

theorem empty_full [IsEmpty D] (Φ : CPTPMap D F) (X : Sq D) (Y : Sq F) (hu : s < 1)
    (t : ℝ) : Full Φ X Y s t := by
  intro I _ _ T _
  have h : T = 0 := by
    ext i j : 1
    exact isEmptyElim i.2
  rw [h,CPTPMap.apply,CPMap.apply_zero,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.zero_mul,zero_gauge _ hu,zero_gauge _ hu,mul_zero]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

end JointLift

#print axioms JointLift.no_empty_channel
#print axioms JointLift.no_cancel_empty
#print axioms JointLift.emptyChannel
#print axioms JointLift.zero_gauge
#print axioms JointLift.empty_full
