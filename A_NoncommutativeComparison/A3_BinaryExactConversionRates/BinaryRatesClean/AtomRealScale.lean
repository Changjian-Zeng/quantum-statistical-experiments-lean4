import LayerAtom

noncomputable section
namespace NearForms
open JointGrid RayForms CongruentForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 1100000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L} {n : ℕ} {t : ℝ}

theorem atom_weight (h : Ordinary c g) (v : Atom c X Y n) (ht : 0 < t) :
    weightFactor c (fun i => t * v.s i) = t * weightFactor c v.s := by
  have eq : weightFactor c (fun i => t * v.s i) =
      weightFactor c (fun _ => t) * weightFactor c v.s := by
    unfold weightFactor
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_rpow ht.le (v.nn i)
  rw [eq, weight_const h.degree ht]

def atom_scale (h : Ordinary c g) (v : Atom c X Y n) (ht : 0 < t) : Atom c X Y n where
  U := Real.sqrt t • v.U
  b := t * v.b
  s := fun i => t * v.s i
  positive := mul_pos ht v.positive
  bound := by
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt ht.le, ← smul_smul]
    exact smul_le_smul_of_nonneg_left v.bound ht.le
  nn := fun i => mul_nonneg ht.le (v.nn i)
  order := by
    intro i
    rw [Matrix.smul_mul, conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt ht.le, ← smul_smul]
    exact smul_le_smul_of_nonneg_left (v.order i) ht.le
  valid := by
    rw [atom_weight h v ht]
    exact mul_pos ht v.valid

theorem atom_scale_gram (h : Ordinary c g) (v : Atom c X Y n) (ht : 0 < t) :
    (atom_scale h v ht).gram = t • v.gram := by
  change (Real.sqrt t • v.U)ᴴ * (Real.sqrt t • v.U) = t • (v.Uᴴ * v.U)
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt ht.le]

theorem atom_scale_mass (h : Ordinary c g) (v : Atom c X Y n) (ht : 0 < t) (θ : ℝ) :
    (atom_scale h v ht).mass θ = t * v.mass θ := by
  change (t * v.b) ^ (1 - θ) * weightFactor c (fun i => t * v.s i) ^ θ = _
  rw [atom_weight h v ht, mul_rpow ht.le v.positive.le, mul_rpow ht.le v.valid.le,
    mul_mul_mul_comm, ← rpow_add ht, sub_add_cancel, rpow_one, Atom.mass]

end NearForms

#print axioms NearForms.atom_weight
#print axioms NearForms.atom_scale
#print axioms NearForms.atom_scale_gram
#print axioms NearForms.atom_scale_mass
