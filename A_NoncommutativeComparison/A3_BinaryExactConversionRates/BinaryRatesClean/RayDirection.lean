import CommonRay
import RayAmplify
import RayCauchy
import RayKernel
import PureGrid
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

open ExteriorPowers
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

def Direction (c : L → ℝ) (G : L → Sq D) (v : D → ℂ) (t : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ j : (Fin n → D) → ℂ,
    t ^ n * ‖star j ⬝ᵥ (fun w => ∏ a, v (w a))‖^2 ≤
      weightFactor c (fun i => (star j ⬝ᵥ (tensorPowerMat (G i) n *ᵥ j)).re)

def pairKernel (X Y : Packet L) (i : L) : Sq (X.D × Y.D) :=
  (X.val i).map star ⊗ₖ (Y.val i)⁻¹

omit [Fintype L] in
theorem pair_positive (X Y : Packet L) (i : L) : (pairKernel X Y i).PosDef :=
  kernel_pos (X.hp i) (Y.hp i)

theorem ray_direction (h : Ordinary c g) {x : X.D → ℂ} (p : RayTest c g X x)
    (Y : Packet L) [Nonempty Y.D] (y : Y.D → ℂ) (hy : star y ⬝ᵥ y = 1) :
    Direction c (pairKernel X Y) (paired (star x) y) (symRadius c g X / symRadius c g Y) := by
  intro n hn j
  let U := RayForms.unpack j * symColumn X.D n
  let s (i : L) := (star j ⬝ᵥ (tensorPowerMat (pairKernel X Y i) n *ᵥ j)).re
  have hu := ray_branch p hn (Y.tensor n) U (s:=s)
    (fun i => (kernel_bound (X.hp i) (Y.hp i) n j).1)
    (fun i => (kernel_bound (X.hp i) (Y.hp i) n j).2)
  have pos := (radius_pos_iff h Y).mpr ‹_›
  rw [radius_tensor h Y] at hu
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos pos n)]
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sym_nonneg h X) n)
  change ‖star j ⬝ᵥ (fun w => ∏ a, (star (x (w a).1) * y (w a).2))‖^2 ≤
    ∑ i, ‖((RayForms.unpack j * symColumn X.D n) *ᵥ pureCoord n x) i‖^2
  rw [unpack_pair,← Matrix.mulVec_mulVec,pure_expand]
  exact word_cauchy y hy n _

def amplified (Y : Packet L) := Y.prod (identPacket L Y.D)

theorem pure_direction (h : Ordinary c g) (e : Expanding g) (X : Packet L) [Nonempty X.D] :
    ∃ x : X.D → ℂ, star x ⬝ᵥ x = 1 ∧ ∀ Y : Packet L, Nonempty Y.D →
      Direction c (pairKernel X (amplified Y)) (paired (star x) (omega Y.D))
        (symRadius c g X / symRadius c g Y) := by
  obtain ⟨x,hx,p⟩ := common_ray h e X
  refine ⟨x,by rw [contact_dot,hx,Complex.ofReal_one],?_⟩
  intro Y ne
  have : Nonempty (amplified Y).D := inferInstanceAs (Nonempty (Y.D × Y.D))
  have d := ray_direction h p (amplified Y) (omega Y.D) (omega_unit Y.D)
  rw [show symRadius c g (amplified Y) = symRadius c g Y from radius_amplify h Y] at d
  exact d

end RayForms
#print axioms RayForms.Direction
#print axioms RayForms.pairKernel
#print axioms RayForms.pair_positive
#print axioms RayForms.ray_direction
#print axioms RayForms.amplified
#print axioms RayForms.pure_direction
