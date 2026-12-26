import ResidualLimit
import WeightCases
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

def scalarInput (x : L → ℝ) : Packet L :=
  packetOf (fun i => exp (x i) • (1:Sq Unit)) fun _ => Matrix.PosDef.one.smul (exp_pos _)

def Expanding (g : Packet L → ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {X Y : L → Sq E}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (K : Sq E),
    1 ≤ Kᴴ*K → (∀ i, Y i = K * X i * Kᴴ) → g (packetOf X hx) ≤ g (packetOf Y hy)

structure Ordinary [Fintype L] (c : L → ℝ) (g : Packet L → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  degree : 0 < ∑ i, c i
  pos : ∀ X : Packet L, Nonempty X.D → 0 < g X
  add : ∀ X Y, g (X.sum Y) = g X + g Y
  mul : ∀ X Y, g (X.prod Y) = g X * g Y
  scalar : ∀ x, g (scalarInput x) = exp (∑ i, x i * c i)
  unitary : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ*U = 1 → U*Uᴴ = 1 →
    (∀ i, U * X.val i = Y.val i * U) → g X = g Y
  mono : ∀ {E : Type} [Fintype E] [DecidableEq E] {X Y : L → Sq E}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef), (∀ i, X i ≤ Y i) →
    g (packetOf X hx) ≤ g (packetOf Y hy)

def posCoeff (w p : L → ℝ) (i : L) := p i / w i

def negCoeff [Fintype L] [DecidableEq L] (b : L) (w p : L → ℝ) (i : L) :=
  if i = b then -(∑ j, p j / w j) else p i / w i

variable [Fintype L] [DecidableEq L]

theorem neg_degree (b : L) (w p : L → ℝ) :
    ∑ i, negCoeff b w p i = p b / (-w b) := by
  have e : ∑ i ∈ Finset.univ.erase b, negCoeff b w p i =
      ∑ i ∈ Finset.univ.erase b, p i / w i :=
    Finset.sum_congr rfl fun _ hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [← Finset.sum_erase_add _ (negCoeff b w p) (Finset.mem_univ b),e,
    negCoeff,ite_eq_left rfl,← Finset.sum_erase_add _ (fun i => p i / w i) (Finset.mem_univ b),
    div_neg]
  ring

theorem neg_identity (b : L) (w p x : L → ℝ) :
    ∑ i, ((x i - x b) * (p i / w i)) = ∑ i, x i * negCoeff b w p i + x b * (p b / w b) := by
  have e : ∑ i ∈ Finset.univ.erase b, x i * negCoeff b w p i =
      ∑ i ∈ Finset.univ.erase b, x i * (p i / w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [negCoeff,ite_eq_right (Finset.ne_of_mem_erase hi)]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_erase_add _ (fun i => x i * negCoeff b w p i) (Finset.mem_univ b),e,
    ← Finset.sum_erase_add _ (fun i => x i * (p i / w i)) (Finset.mem_univ b),
    negCoeff,ite_eq_left rfl]
  ring

end CongruentForms
#print axioms CongruentForms.scalarInput
#print axioms CongruentForms.Expanding
#print axioms CongruentForms.Ordinary
#print axioms CongruentForms.posCoeff
#print axioms CongruentForms.negCoeff
#print axioms CongruentForms.neg_degree
#print axioms CongruentForms.neg_identity
