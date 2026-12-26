import TargetTest
import FullEcho
import FullRank
import FullWeight
import PolarMetric
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open CircleLimits

def reflected (Z : Sq D) (d : ℝ) (k : D × D) : ℂ := Z k.2 k.1 / (√d : ℂ)

def PairedTest (p : L → ℝ) (G : L × L → Sq D) (x : D → ℂ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ q : (Fin n → D) → ℂ,
    ∀ t : L → ℝ, ∑ i, p i * t i = 0 →
      amplitude x n q ≤ 4 * ∑ k : L × L, p k.1 * p k.2 *
        (exp ((n:ℝ)*(t k.1+t k.2)) * component (G k) n q)

omit [DecidableEq D] in
theorem scaled_amplitude (Z : Sq D) {d : ℝ} (hd : 0 < d)
    (n : ℕ) (Q : Sq (Fin n → D)) :
    amplitude (reflected Z d) n (fullVec n Q) =
      ‖(tensorPowerMat Z n * Qᴴ).trace‖ ^ 2 / (d ^ n) := by
  have v : wordVector (reflected Z d) n =
      ((↑(√d) : ℂ)^n)⁻¹ • fullVec n (tensorPowerMat Z n) :=
    full_echo_div Z (√d) n
  rw [amplitude,v,dotProduct_smul,unpack_dot,full_unpack,full_unpack,smul_eq_mul,
    norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,← pow_mul,mul_comm n, pow_mul,Real.sq_sqrt hd.le,div_eq_inv_mul]

theorem paired_test {p : L → ℝ} {G : L → Sq D} {Z : Sq D}
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (a : ∀ i, (G i).PosDef)
    (b : TargetTest p G Z) {d : ℝ} (hd : 0 < d)
    (r : ∀ n, ((tensorPowerMat Z n).rank : ℝ) ≤ d^n) :
    PairedTest p (doubled G) (reflected Z d) := by
  intro n h q t e
  obtain ⟨Q,rfl⟩ := full_surjective D D n q
  have hp := target_pos hn hs a t n
  have m := polar_metric hp (tensorPowerMat Z n) Q (target_bound hn hs a b t e n h)
  rw [scaled_amplitude Z hd,div_le_iff₀ (pow_pos hd n),← full_weight]
  have pos := full_trace_nonneg hp Q
  apply m.trans
  rw [mul_right_comm 4 _ (d^n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (r n) (by norm_num)) pos

def doubleVector (u v : D → ℂ) (E : Type) [Fintype E] [DecidableEq E] :=
  reflected (marker u v E) (Fintype.card E : ℝ)

theorem vector_to_paired (h : Ordinary c g) [Nonempty Y.D] {θ : ℝ} {s : ℂ}
    (ht : 0 < θ) (hu : θ ≤ 1) (b : VectorWitness c X Y θ s) :
    ∃ u v : X.D → ℂ, star u ⬝ᵥ v = s ∧
      PairedTest (enlarged θ c) (doubled (augmented X Y)) (doubleVector u v Y.D) := by
  obtain ⟨u,v,e,p⟩ := target_test b
  obtain ⟨nn,tot⟩ := enlarged_law h ht hu
  refine ⟨u,v,e,paired_test nn tot (augmented_pos X Y) p
    (by exact_mod_cast Fintype.card_pos (α := Y.D)) ?_⟩
  intro n
  exact_mod_cast full_rank u v Y.D n
end TargetForms
#print axioms TargetForms.reflected
#print axioms TargetForms.PairedTest
#print axioms TargetForms.scaled_amplitude
#print axioms TargetForms.paired_test
#print axioms TargetForms.doubleVector
#print axioms TargetForms.vector_to_paired
