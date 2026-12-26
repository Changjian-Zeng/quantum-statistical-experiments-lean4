import ArcAverage
import ArcPolynomial
import PerturbPower
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {J : Type} [Fintype J] [Nonempty J]

omit [Fintype L] in
theorem arc_split (V : J → Sq D) (p : J → Prop) [DecidablePred p] (A : L → Sq D)
    (ha : ∀ l, (A l).PosSemidef) (a ε : ℝ) (hp : 0 ≤ a)
    (good : ∀ i, p i → ∀ l, V i * A l * (V i)ᴴ ≤ a • A l)
    (bad : ∀ i, ¬ p i → (V i)ᴴ * V i ≤ ε^2 • (1:Sq D)) :
    ∃ F : Sq D, (F-arcAverage V)ᴴ * (F-arcAverage V) ≤ ε^2 • (1:Sq D) ∧
      ∀ l, F * A l * Fᴴ ≤ a • A l := by
  let W (i : J) := if p i then V i else 0
  let H (i : J) := (W i - V i)ᴴ
  have e : arcAverage H = (arcAverage W - arcAverage V)ᴴ := by
    simp only [H,arcAverage,conjTranspose_sub,Finset.sum_sub_distrib,conjTranspose_smul,
      conjTranspose_sum,smul_sub,star_inv₀,star_natCast]
  refine ⟨arcAverage W,?_,fun l => arc_average W (ha l) (fun i => ?_)⟩
  · have k : ∀ i, H i * 1 * (H i)ᴴ ≤ ε^2 • (1:Sq D) := by
      intro i
      by_cases s : p i
      · simpa [H,W,s] using (smul_nonneg (sq_nonneg ε) (zero_le_one : (0:Sq D) ≤ 1))
      · simpa [H,W,s] using bad i s
    have t := arc_average H Matrix.PosSemidef.one k
    rwa [e,conjTranspose_conjTranspose,Matrix.mul_one] at t
  · by_cases s : p i
    · simpa [W,s] using good i s l
    · simpa [W,s] using ((ha l).smul hp).nonneg

theorem phase_bound {R : Sq D} (t : ℂ) {b : ℝ} {n : ℕ}
    (h : Rᴴ * R = 1) (ht : ‖t‖ ≤ exp (-b)) :
    (t^n • R)ᴴ * (t^n • R) ≤ (exp (-(b*n)))^2 • (1:Sq D) := by
  have e : exp (-(b*n)) = exp (-b)^n := by rw [← exp_nat_mul]; congr 1; ring
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,mul_comm (star _),
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.coe_smul,norm_pow,e]
  exact smul_le_smul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) ht n) 2)
    (zero_le_one : (0:Sq D) ≤ 1)

end NearForms
#print axioms NearForms.arc_split
#print axioms NearForms.phase_bound
