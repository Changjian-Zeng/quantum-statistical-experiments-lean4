import SectionInput
import SectionTop
import SectionPoint
import SectionPair
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
open CircleLimits SphereMoments
variable {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

abbrev overlap (N M : ∀ W : Packet (Pairs L), Sq W.D) :=
  coupled (secondRead M) (firstRead N)

variable {N M : ∀ W : Packet (Pairs L), Sq W.D}

theorem overlap_pos (n : Compatible N) (m : Compatible M) (X : Packet L) :
    (overlap N M X).PosDef :=
  coupled_pos (A:=secondRead M) (B:=firstRead N) (X:=X) (m.pos _) (n.pos _)

theorem inverse_pair (n : Compatible N) (m : Compatible M)
    (cj : ∀ W, N (conjInput W) = (M W).map star)
    (iv : ∀ W, N (invInput W) = (M W)⁻¹) (X Y : Packet L) [Nonempty Y.D] (u v : X.D → ℂ) :
    inverseForm (N (pairedPacket X Y)) (doubleVector u v Y.D) =
    inverseForm (secondRead M X) u * inverseForm (firstRead N X) v *
      (secondRead M Y * firstRead N Y).trace.re / (Fintype.card Y.D : ℝ) := by
  let z := doubleVector u v Y.D
  refine (congrArg (fun A : Sq ((X.D × Y.D) × (X.D × Y.D)) =>
    (star z ⬝ᵥ (A *ᵥ z)).re) (paired_inverse n m cj iv X Y)).trans ?_
  exact section_pair u v (A:=secondRead M X) (B:=firstRead N X)
    (C:=secondRead M Y) (F:=firstRead N Y) (m.pos _) (n.pos _) (m.pos _) (n.pos _)

theorem inv_nn {A : Sq D} (ha : A.PosDef) (u : D → ℂ) : 0 ≤ inverseForm A u :=
  (Complex.nonneg_iff.mp (ha.inv.posSemidef.dotProduct_mulVec_nonneg u)).1

theorem overlap_bound (n : Compatible N) (m : Compatible M)
    (cj : ∀ W, N (conjInput W) = (M W).map star)
    (iv : ∀ W, N (invInput W) = (M W)⁻¹) (X Y : Packet L)
    [Nonempty X.D] [Nonempty Y.D] (u v : X.D → ℂ)
    (b : inverseForm (N (pairedPacket X Y)) (doubleVector u v Y.D) ≤ 2) :
    ‖star u ⬝ᵥ v‖^2 * topValue (overlap N M) 1 Y ≤
      (2 * (Fintype.card Y.D : ℝ)) * topValue (overlap N M) 1 X := by
  rw [inverse_pair n m cj iv,div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=Y.D))] at b
  let f := inverseForm (secondRead M X) u * inverseForm (firstRead N X) v
  have hf : 0 ≤ f := mul_nonneg (inv_nn (A:=secondRead M X) (m.pos _) u) (inv_nn (A:=firstRead N X) (n.pos _) v)
  have bound : f * topValue (overlap N M) 1 Y ≤ 2 * (Fintype.card Y.D : ℝ) :=
    (mul_le_mul_of_nonneg_left (coupled_trace (A:=secondRead M) (B:=firstRead N)
      Y (m.pos _) (n.pos _)) hf).trans b
  have pos := top_nonneg (fun W => (overlap_pos n m W).posSemidef) one_pos
  have r := coupled_peak (A:=secondRead M) (B:=firstRead N) X (m.pos _) (n.pos _) u v
  apply (mul_le_mul_of_nonneg_right r (pos Y)).trans
  rw [mul_assoc,mul_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left bound (pos X)

variable [Fintype L] {I : Type*} {w : Pairs L → ℝ} {p : I → Pairs L → ℝ}
    {R S : I → ∀ W : Packet (Pairs L), Sq W.D}

theorem section_compare (nn : ∀ i, 0 ≤ w i) (total : ∑ i,w i = 1)
    (d : CircleLaw w p R S) (a : StaticChecks p R)
    (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D] (u v : X.D → ℂ)
    (h : AllDegrees w (doubled (augmented X Y)) (doubleVector u v Y.D) 1) :
    ∃ i, p i = w ∧ ‖star u ⬝ᵥ v‖^2 * topValue (overlap (R i) (S i)) 1 Y ≤
      (2 * (Fintype.card Y.D : ℝ)) * topValue (overlap (R i) (S i)) 1 X := by
  have hd : 0 < ∑ i,w i := total.symm ▸ one_pos
  have sec := section_of_sphere (d.data hd) (sphere_of_static hd d a)
  have h' : AllDegrees w (pairedPacket X Y).val (doubleVector u v Y.D) 1 := by
    rw [paired_matrix]
    exact h
  obtain ⟨i,e,b⟩ := section_point nn total sec (pairedPacket X Y) _ h'
  exact ⟨i,e,overlap_bound (d.left i) (d.right i) (d.cj i) (d.iv i) X Y u v b⟩
end TargetForms
#print axioms TargetForms.overlap
#print axioms TargetForms.overlap_pos
#print axioms TargetForms.inverse_pair
#print axioms TargetForms.inv_nn
#print axioms TargetForms.overlap_bound
#print axioms TargetForms.section_compare
