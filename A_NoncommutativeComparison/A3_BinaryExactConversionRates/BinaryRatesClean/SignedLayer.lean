import NearSteep
import RayDirection
import SignedBox
import SignedSelection
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open ExteriorPowers
variable {J : Type} [Fintype J] {n : ℕ}
structure Layer (X Y : Packet L) (n : ℕ) (J : Type) [Fintype J] where
  U : J → Matrix (Fin n → Y.D) (↥(typeSet X.D n)) ℂ
  σ : J → ℝ
  b : J → ℝ
  s : J → L → ℝ
  sign : ∀ j, σ j = 1 ∨ σ j = -1
  total : (∑ j, σ j • ((U j)ᴴ * U j)) = 1
  positive : ∀ j, 0 < b j
  bound : ∀ j, (U j)ᴴ * U j ≤ b j • (1:Sq ↥(typeSet X.D n))
  nn : ∀ j i, 0 ≤ s j i
  order : ∀ j i, U j * symAct (X.val i) n * (U j)ᴴ ≤ s j i • tensorPowerMat (Y.val i) n

def Layer.mass (v : Layer X Y n J) (c : L → ℝ) (θ : ℝ) :=
  ∑ i, v.b i ^ (1-θ) * weightFactor c (v.s i) ^ θ

def Layer.sharp (v : Layer X Y n J) : Prop :=
  ∀ j (r : ℝ), (v.U j)ᴴ * v.U j ≤ r • (1:Sq ↥(typeSet X.D n)) → v.b j ≤ r

theorem Layer.select (h : Ordinary c g) (v : Layer X Y n J) (sh : v.sharp)
    {x y θ z K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (lo : ∀ i, x • (1:Sq X.D) ≤ X.val i) (hi : ∀ i, Y.val i ≤ y • (1:Sq Y.D))
    (ht : 0 < θ) (hk : -log (x/y)+z ≤ K) (gap : v.mass c θ < exp (n*z)^θ)
    (u : X.D → ℂ) (hu : (∑ i, ‖u i‖^2) = 1) :
    ∃ i, weightFactor c (v.s i)/v.b i < exp (n*z) ∧
      exp (-K*θ*n) < (∑ k, ‖(v.U i *ᵥ pureCoord n u) k‖^2)/v.b i := by
  have floor (i : J) := weighted_power_floor h hx hy (v.positive i)
    (fun j => (Y.hp j).posSemidef) lo hi (sh i) (v.nn i) (v.order i)
  have xy := div_pos hx hy
  exact signed_selection v.U (a:=fun i => weightFactor c (v.s i))
    (fun i => (mul_pos (pow_pos xy _) (v.positive i)).trans_le (floor i))
    v.positive v.bound (fun i => (v.sign i).elim Eq.le (fun e => by rw [e]; norm_num))
    v.total ht (Nat.cast_nonneg n) hk (fun i => by
      rw [neg_neg,mul_comm (log (x/y)),Real.exp_nat_mul,Real.exp_log xy]
      exact floor i) gap (pure_length u hu n)

def FixedLayers (c : L → ℝ) (X Y : Packet L) (a θ : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (J : Type) [Fintype J] [Nonempty J] (v : Layer X Y n J),
    (∀ j, 0 < weightFactor c (v.s j)) → (a ^ n) ^ θ ≤ v.mass c θ

end RayForms
#print axioms RayForms.Layer
#print axioms RayForms.Layer.mass
#print axioms RayForms.Layer.sharp
#print axioms RayForms.Layer.select
#print axioms RayForms.FixedLayers
