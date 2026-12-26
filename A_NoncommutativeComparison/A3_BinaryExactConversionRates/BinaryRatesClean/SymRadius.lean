import SymPacket
import RectangularOrder
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

def lowerSetOf (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) : Set ℝ :=
  {z | 0 ≤ z ∧ ∀ n : ℕ, 0 < n → (z^(∑ i, c i))^n ≤ g (symPacket X n)}

def symRadius (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) :=
  sSup (lowerSetOf c g X)

theorem sym_maximum (h : Ordinary c g) (X : Packet L) :
    IsGreatest (lowerSetOf c g X) (symRadius c g X) := by
  have emptyTest : (0 : ℝ) ∈ lowerSetOf c g X := by
    refine ⟨le_rfl, fun n hn => ?_⟩
    rw [Real.zero_rpow h.degree.ne',zero_pow hn.ne']
    exact value_nonneg h _
  have bounded : BddAbove (lowerSetOf c g X) := by
    refine ⟨g (symPacket X 1) ^ (∑ i,c i)⁻¹, ?_⟩
    intro z hz
    have e := hz.2 1 one_pos
    rw [pow_one] at e
    have res := rpow_le_rpow (rpow_nonneg hz.1 _) e (inv_pos.mpr h.degree).le
    rwa [← rpow_mul hz.1,mul_inv_cancel₀ h.degree.ne',rpow_one] at res
  have closed : IsClosed (lowerSetOf c g X) := by
    change IsClosed (Set.Ici (0:ℝ) ∩ {z : ℝ | ∀ n : ℕ, 0 < n →
      (z^(∑ i,c i))^n ≤ g (symPacket X n)})
    apply isClosed_Ici.inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le
      ((continuous_id.rpow_const (fun _ => Or.inr h.degree.le)).pow n) continuous_const
  exact ⟨closed.csSup_mem ⟨0,emptyTest⟩ bounded,fun _ e => le_csSup bounded e⟩

theorem sym_nonneg (h : Ordinary c g) (X : Packet L) : 0 ≤ symRadius c g X :=
  (sym_maximum h X).1.1

theorem sym_above (h : Ordinary c g) (X : Packet L) {y : ℝ} (hy : symRadius c g X < y) :
    ∃ m : ℕ, 0 < m ∧ g (symPacket X m) < (y^(∑ i,c i))^m := by
  by_contra! e
  exact hy.not_ge ((sym_maximum h X).2 ⟨(sym_nonneg h X).trans hy.le,e⟩)

end CongruentForms
#print axioms CongruentForms.lowerSetOf
#print axioms CongruentForms.symRadius
#print axioms CongruentForms.sym_maximum
#print axioms CongruentForms.sym_nonneg
#print axioms CongruentForms.sym_above
