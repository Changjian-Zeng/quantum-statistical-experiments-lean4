import RayOpen
import RayLower
import RayUniform
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

theorem common_ray (h : Ordinary c g) (e : Expanding g) (X : Packet L) [Nonempty X.D] :
    ∃ x : X.D → ℂ, (∑ i, ‖x i‖^2) = 1 ∧ RayTest c g X x := by
  by_contra! bad
  let S := {x : X.D → ℂ | (∑ i, ‖x i‖^2) = 1}
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp (sphere_compact X.D)
  let _ : Nonempty ↥S := (sphere_nonempty X.D).to_subtype
  let P (x : ↥S) := PowerBound c g X x.val
  obtain ⟨M,hM,b,hb,lt,up⟩ := uniform_orders P
    (fun x => failure_open h x (bad x.val x.property))
    (fun _ _ _ _ u => PowerBound.mono h u)
    (fun _ _ _ u => PowerBound.power h u)
  exact polynomial_obstruction M (2*Fintype.card X.D) hb lt (fun n hn =>
    lower_all (X:=X) h e (M*n) (pow_nonneg hb _) (fun x hx => up n hn ⟨x,hx⟩))

theorem ray_branch {x : X.D → ℂ} (p : RayTest c g X x) {n : ℕ} (hn : 0 < n)
    (Y : Packet L) (U : Matrix Y.D (↥(typeSet X.D n)) ℂ) {s : L → ℝ}
    (hs : ∀ i, 0 ≤ s i) (le : ∀ i, U * symAct (X.val i) n * Uᴴ ≤ s i • Y.val i) :
    symRadius c g X ^ n * (∑ i, ‖(U *ᵥ pureCoord n x) i‖^2) ≤ weightFactor c s * symRadius c g Y :=
  p n hn ⟨Y,U,s,hs,le⟩

end RayForms
#print axioms RayForms.common_ray
#print axioms RayForms.ray_branch
