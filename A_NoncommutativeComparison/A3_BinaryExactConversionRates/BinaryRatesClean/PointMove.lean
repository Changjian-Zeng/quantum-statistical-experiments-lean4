import PointOrder
import GaugeAction
import SlotIndex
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

theorem gauge_permute (e : I ≃ D) {A : Sq D} (ha : A.PosSemidef) (hu : s < 1) :
    gauge s (A.submatrix e e) = gauge s A := by
  rw [← permute_sandwich]
  exact gauge_iso (permute_iso e) ha hu

theorem Point.lift (a : Point Φ X Y s t) (hu : s < 1) (e : I ≃ D) (f : J ≃ O)
    {Γ : CPTPMap I J} (act : ∀ T, Γ.apply (T.submatrix e e) = (Φ.apply T).submatrix f f) :
    Point Γ (X.submatrix e e) (Y.submatrix f f) s t := by
  intro T ht
  let R := T.submatrix e.symm e.symm
  have rp : R.PosSemidef := ht.submatrix _
  have er : R.submatrix e e = T := by
    ext i j : 1
    simp [R]
  rw [← er,act]
  simp only [conjTranspose_submatrix,submatrix_mul_equiv]
  rw [gauge_permute f ((Φ.apply_posSemidef rp).mul_mul_conjTranspose_same Y) hu,
    gauge_permute e (rp.mul_mul_conjTranspose_same X) hu]
  exact a _ rp

theorem Point.descend {Γ : CPTPMap I J} (hu : s < 1) (e : I ≃ D) (f : J ≃ O)
    (act : ∀ T, Γ.apply (T.submatrix e e) = (Φ.apply T).submatrix f f)
    (a : Point Γ (X.submatrix e e) (Y.submatrix f f) s t) : Point Φ X Y s t := by
  intro T ht
  have r := a (T.submatrix e e) (ht.submatrix _)
  rw [act] at r
  simp only [conjTranspose_submatrix,submatrix_mul_equiv] at r
  rwa [gauge_permute f ((Φ.apply_posSemidef ht).mul_mul_conjTranspose_same Y) hu,
    gauge_permute e (ht.mul_mul_conjTranspose_same X) hu] at r

end JointGrid
#print axioms JointGrid.gauge_permute
#print axioms JointGrid.Point.lift
#print axioms JointGrid.Point.descend
