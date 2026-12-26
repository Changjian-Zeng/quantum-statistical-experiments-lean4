import GramProfile
import RayPeakSelection
import GramPositive
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

structure Realized (c : L → ℝ) (g : Packet L → ℝ) (ψ : ℝ → ℝ) : Prop where
  represents : ∃ (X : Packet L) (_ : Nonempty X.D) (T B : Sq X.D) (K : ℝ),
    0 < K ∧ (∀ z ∈ Set.Ioo (-1:ℝ) 1, (T+z • B).PosDef) ∧
    K * envelope c g X T ≤ 1 ∧ ∀ z, ψ z = K * profile c g X T B z

theorem Realized.rise (h : Ordinary c g) {ψ : ℝ → ℝ} (p : Realized c g ψ)
    {x : ℝ} (hx : 0 < x) (hy : exp 1*x < 1) :
    exp 1 * ψ x - (exp 1 - 1) ≤ ψ (exp 1 * x) := by
  obtain ⟨W,_,T,B,K,hk,hp,le,r⟩ := p.represents
  have e := profile_rise (X:=W) h (T:=T) (B:=B) (fun z hz => (hp z hz).posSemidef) hx hy
  have a := mul_le_mul_of_nonneg_left le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (zero_le_one : (0:ℝ) ≤ 1)))
  rw [r,r]
  linarith only [a,mul_le_mul_of_nonneg_left e hk.le]

def Near (c : L → ℝ) (g : Packet L → ℝ) (N b η C : ℝ) : Prop :=
  ∃ (W : Packet L) (_ : Nonempty W.D) (T : Sq W.D) (m M : ℝ),
    0 < m ∧ 0 < M ∧ (∀ i, m • (1:Sq W.D) ≤ W.val i) ∧
    (∀ i, W.val i ≤ M • (1:Sq W.D)) ∧ 2*M/m ≤ exp (C*N) ∧
    T ≤ 1 ∧ (1:Sq W.D)-T ≤ (1/(4*exp (N*b))) • (1:Sq W.D) ∧
    exp (η*N) * envelope c g W T ≤ symRadius c g W

end RayForms
#print axioms RayForms.Realized
#print axioms RayForms.Realized.rise
#print axioms RayForms.Near
