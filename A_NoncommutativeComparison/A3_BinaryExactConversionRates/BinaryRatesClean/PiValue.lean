import PiPositive

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2800000

variable {L : Type} {g : Packet L → ℝ} {c : L → ℝ}

def piPacket {J : Type} [Fintype J] [DecidableEq J] (P : J → Packet L) : Packet L where
  D := ∀ j, (P j).D
  val := fun i => piMat (fun j => (P j).val i)
  hp := fun i => piMat_posDef (fun j => (P j).hp i)

variable [Fintype L]

theorem pi_value {J : Type} [Fintype J] [DecidableEq J] (h : Ordinary c g) (P : J → Packet L) :
    g (piPacket P) = ∏ j, g (P j) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun K _ => ∀ [DecidableEq K] (Q : K → Packet L), g (piPacket Q) = ∏ k, g (Q k))
    ?_ ?_ ?_ J P
  · intro J K _ e ih _ P
    let _ := Fintype.ofEquiv K e.symm
    let Q := fun j => P (e j)
    have r : g (piPacket Q) = g (piPacket P) := by
      let a := Equiv.piCongrLeft (fun k => (P k).D) e
      refine ordinary_reindex h a (fun i => ?_)
      ext x y : 1
      change (∏ k, (P k).val i (a x k) (a y k)) = ∏ j, (P (e j)).val i (x j) (y j)
      rw [← Equiv.prod_comp e]
      exact Finset.prod_congr rfl fun j _ => congrArg₂ ((P (e j)).val i)
        (Equiv.piCongrLeft_apply_apply (fun k => (P k).D) e x j)
        (Equiv.piCongrLeft_apply_apply (fun k => (P k).D) e y j)
    rw [← r,ih]
    exact Equiv.prod_comp e (fun k => g (P k))
  · intro _ P
    have r : g (piPacket P) = g (scalarInput (fun _ => 0)) := by
      refine ordinary_reindex h (Equiv.ofUnique (∀ j, (P j).D) Unit) (fun i => ?_)
      ext x y : 1
      change (exp 0 • (1:Sq Unit)) () () = ∏ j, (P j).val i (x j) (y j)
      simp
    rw [r,h.scalar]
    simp
  · intro J _ ih _ P
    let Q := fun j => P (some j)
    have r : g (piPacket P) = g ((P none).prod (piPacket Q)) := by
      refine ordinary_reindex h (Equiv.piOptionEquivProd (β := fun j => (P j).D)) (fun i => ?_)
      ext x y : 1
      exact (Fintype.prod_option (fun j => (P j).val i (x j) (y j))).symm
    rw [r,h.mul,ih,Fintype.prod_option]

end CongruentForms
#print axioms CongruentForms.piPacket
#print axioms CongruentForms.pi_value
