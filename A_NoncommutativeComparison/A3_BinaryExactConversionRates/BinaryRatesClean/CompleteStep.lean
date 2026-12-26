import PointMove
import Amplify
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D O F I J K : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {s t u : ℝ} {X : Sq D} {Y : Sq O} {B : Sq F}
    {Φ : CPTPMap D O} {Ψ : CPTPMap O F}

def Full (Φ : CPTPMap D O) (X : Sq D) (Y : Sq O) (s t : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    Point (amp I Φ) ((1:Sq I) ⊗ₖ X) ((1:Sq I) ⊗ₖ Y) s t

theorem Full.trans (a : Full Φ X Y s t) (b : Full Ψ Y B s u) :
    Full (Ψ.comp Φ) X B s (t+u) := by
  intro I fi di
  exact ((a I).trans (b I)).congr fun _ => by rw [CPTPMap.comp_apply,amp_comp]

theorem Full.mono (a : Full Φ X Y s t) (le : t ≤ u) : Full Φ X Y s u := by
  intro I fi di
  exact (a I).mono le

theorem Full.weight (a : Full Φ X Y s t) (R : Sq I) :
    Point (amp I Φ) (R ⊗ₖ X) (R ⊗ₖ Y) s t := by
  intro T ht
  have e := a I _ (ht.mul_mul_conjTranspose_same (R ⊗ₖ (1:Sq D)))
  rw [amp_conj] at e
  have fac {D : Type} [Fintype D] [DecidableEq D] (H : Sq D) (A : Sq (I × D)) :
      ((1:Sq I) ⊗ₖ H) * ((R ⊗ₖ (1:Sq D))*A*(R ⊗ₖ (1:Sq D))ᴴ) * ((1:Sq I) ⊗ₖ H)ᴴ =
        (R ⊗ₖ H)*A*(R ⊗ₖ H)ᴴ := by
    have k : ((1:Sq I) ⊗ₖ H) * (R ⊗ₖ (1:Sq D)) = R ⊗ₖ H := by
      rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    conv_rhs => rw [← k]
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rwa [fac,fac] at e

theorem Full.plain (a : Full Φ X Y s t) (hu : s < 1) : Point Φ X Y s t := by
  let e (D : Type) : Unit × D ≃ D := Equiv.punitProd D
  have eq (T : Sq D) : (amp Unit Φ).apply (T.submatrix (e D) (e D)) =
      (Φ.apply T).submatrix (e O) (e O) := by
    ext ⟨i,b⟩ ⟨j,c⟩ : 1
    rw [amp_apply]
    rfl
  apply Point.descend hu (e D) (e O) eq
  have h {D : Type} (T : Sq D) : T.submatrix (e D) (e D) = (1:Sq Unit) ⊗ₖ T := by
    ext ⟨i,b⟩ ⟨j,c⟩ : 1
    rw [kronecker_apply,Subsingleton.elim i j,Matrix.one_apply_eq,one_mul]
    rfl
  rw [h,h]
  exact a Unit

theorem Full.push (a : Full Φ X Y s t) (hu : s < 1) (R : Sq J) :
    Full (amp J Φ) (R ⊗ₖ X) (R ⊗ₖ Y) s t := by
  intro I fi di
  apply Point.descend hu (Equiv.prodAssoc I J D) (Equiv.prodAssoc I J O) (amp_assoc Φ)
  rw [kron_assoc,kron_assoc]
  exact a.weight _

theorem Full.move (a : Full Φ X Y s t) (hu : s < 1) (e : I ≃ D) (f : J ≃ O) :
    Full (relabel e f Φ) (X.submatrix e e) (Y.submatrix f f) s t := by
  intro K fk dk
  let r := Equiv.prodCongr (Equiv.refl K) e
  let l := Equiv.prodCongr (Equiv.refl K) f
  have eq (T : Sq (K × D)) : (amp K (relabel e f Φ)).apply (T.submatrix r r) =
      ((amp K Φ).apply T).submatrix l l := by
    rw [amp_relabel]
    exact relabel_apply r l (amp K Φ) T
  exact (a K).lift hu r l eq

theorem full_self (X : Sq D) (s : ℝ) : Full (CPTPMap.id D) X X s 0 := by
  intro I fi di T ht
  rw [amp_id,mul_zero,exp_zero,one_mul]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

end JointGrid
#print axioms JointGrid.Full
#print axioms JointGrid.Full.trans
#print axioms JointGrid.Full.mono
#print axioms JointGrid.Full.weight
#print axioms JointGrid.Full.plain
#print axioms JointGrid.Full.push
#print axioms JointGrid.Full.move
#print axioms JointGrid.full_self
