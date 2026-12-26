import SignedLayer

noncomputable section
namespace RayForms
open Matrix Real JointGrid CongruentForms QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {L J : Type} [Fintype L] [Fintype J] {X Y : Packet L} {n : ℕ}

theorem trim_selection (v : Layer X Y n J) {c : L → ℝ} {θ C z K : ℝ}
    (ha : ∀ i, 0 < weightFactor c (v.s i)) (ht : 0 < θ) (ht1 : θ ≤ 1) (hk : C+z ≤ K)
    (bound : ∀ i, (v.U i)ᴴ * v.U i ≤
      (weightFactor c (v.s i) / exp (-C*n)) • (1 : Sq ↥(typeSet X.D n)))
    (gap : v.mass c θ < exp (n*z)^θ) (u : X.D → ℂ) (hu : (∑ i, ‖u i‖^2) = 1) :
    ∃ (i : J) (b : ℝ), 0 < b ∧ (v.U i)ᴴ * v.U i ≤ b • (1 : Sq ↥(typeSet X.D n)) ∧
      weightFactor c (v.s i) / b < exp (n*z) ∧
      exp (-K*θ*n) < (∑ k, ‖(v.U i *ᵥ pureCoord n u) k‖^2) / b := by
  let a := fun i => weightFactor c (v.s i)
  let b := fun i => min (v.b i) (a i / exp (-C*n))
  have bp (i : J) : 0 < b i := lt_min (v.positive i) (div_pos (ha i) (exp_pos _))
  have up (i : J) : (v.U i)ᴴ * v.U i ≤ b i • (1 : Sq ↥(typeSet X.D n)) := by
    rcases le_total (v.b i) (a i / exp (-C*n)) with l|l
    · rw [show b i = v.b i from min_eq_left l]
      exact v.bound i
    · rw [show b i = a i / exp (-C*n) from min_eq_right l]
      exact bound i
  have lo (i : J) : exp (-C*n) * b i ≤ a i := by
    rw [mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
  have small : (∑ i, b i ^ (1-θ) * a i ^ θ) < exp (n*z) ^ θ := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) gap
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (bp i).le (min_le_left _ _) (sub_nonneg.mpr ht1))
      (rpow_pos_of_pos (ha i) θ).le
  obtain ⟨i,ok⟩ := signed_selection v.U (a := a) ha bp up
    (fun i => (v.sign i).elim Eq.le (fun e => by rw [e]; norm_num))
    v.total ht (Nat.cast_nonneg n) hk lo small (pure_length u hu n)
  exact ⟨i,b i,bp i,up i,ok⟩

end RayForms
#print axioms RayForms.trim_selection