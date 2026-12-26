import AtomReal

noncomputable section
namespace NearForms
open Matrix QCert JointGrid CongruentForms RayForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y : Packet L}

theorem atom_real_part {n : ℕ} {J : Type} [Fintype J] (v : J → Atom c X Y n)
    (r : J → ℂ) (total : (∑ i, r i • (v i).gram) = 1) :
    (∑ i, (r i).re • (v i).gram) = 1 := by
  have adj := congrArg Matrix.conjTranspose total
  simp only [conjTranspose_sum,conjTranspose_smul,Atom.gram,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_one] at adj
  have pair (i : J) : (r i).re • (v i).gram + (r i).re • (v i).gram =
      r i • (v i).gram + star (r i) • (v i).gram := by
    have eq : ((r i).re : ℂ) + ((r i).re : ℂ) = r i + star (r i) := by
      apply Complex.ext <;> simp
    rw [← Complex.coe_smul,← add_smul,eq,add_smul]
  have e : (2:ℝ) • (∑ i, (r i).re • (v i).gram) = (2:ℝ) • (1 : Sq ↥(typeSet X.D n)) := by
    rw [two_smul,two_smul,← Finset.sum_add_distrib]
    simp only [pair,Finset.sum_add_distrib,total]
    exact congrArg ((1 : Sq ↥(typeSet X.D n)) + ·) adj
  have a := congrArg (fun W : Sq ↥(typeSet X.D n) => (2:ℝ)⁻¹ • W) e
  simpa only [inv_smul_smul₀ (show (2:ℝ) ≠ 0 by norm_num)] using a

theorem complex_bound (h : Ordinary c g) [Nonempty X.D] {a θ : ℝ}
    (p : FixedLayers c X Y a θ) {n : ℕ} (hn : 0 < n) {J : Type} [Fintype J]
    (v : J → Atom c X Y n) (r : J → ℂ) (z : ℂ)
    (total : (∑ i, r i • (v i).gram) = z • (1 : Sq ↥(typeSet X.D n))) :
    ‖z‖ * (a^n)^θ ≤ ∑ i, ‖r i‖ * (v i).mass θ := by
  by_cases hz : z = 0
  · rw [hz,norm_zero,zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) ((v i).mass_pos θ).le
  let s := fun i => z⁻¹ * r i
  have e : (∑ i, s i • (v i).gram) = 1 := by
    simp only [s,mul_smul,← Finset.smul_sum,total,inv_smul_smul₀ hz]
  have b := real_bound h p hn v (fun i => (s i).re) (atom_real_part v s e)
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg z)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((v i).mass_pos θ).le
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (s i)) (norm_nonneg z)).trans_eq ?_
  simp only [s,norm_mul,norm_inv,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]

end NearForms
#print axioms NearForms.atom_real_part
#print axioms NearForms.complex_bound