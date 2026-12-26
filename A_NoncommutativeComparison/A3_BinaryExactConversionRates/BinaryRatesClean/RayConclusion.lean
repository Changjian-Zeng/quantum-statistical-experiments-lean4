import LayerChoice
import GramNear
import RayGrid
import SingleConclusion
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open ExteriorPowers
variable {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def ReadsLayers (c : L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z θ : ℝ, 0 < θ → θ ≤ 1 →
    FixedLayers c X Y (exp z) θ → ∀ u : ℝ, 1 < u →
      ∃ i, exp z * topValue (M i) 1 Y ≤ u * topValue (M i) 1 X

theorem peak_from_layers (h : Ordinary c g) (r : Restores c g) (p : ReadsLayers c M) :
    CommonPeak c g M := by
  intro X Y hx hy u hu
  have a := (radius_pos_iff h X).mpr hx
  have b := (radius_pos_iff h Y).mpr hy
  let w := Real.sqrt u
  have eq : w*w = u := Real.mul_self_sqrt (zero_le_one.trans hu.le)
  have l : 1 < w := by nlinarith [show 0 ≤ w from Real.sqrt_nonneg u]
  have wp : 0 < w := one_pos.trans l
  let z := log ((symRadius c g X / symRadius c g Y)/w)
  have ez : exp z = (symRadius c g X / symRadius c g Y)/w :=
    exp_log (div_pos (div_pos a b) wp)
  have lt : exp z < symRadius c g X / symRadius c g Y := ez.trans_lt (div_lt_self (div_pos a b) l)
  obtain ⟨θ,ht,ub,f⟩ := layer_choice h r X Y lt
  obtain ⟨i,q⟩ := p X Y hx hy z θ ht ub f w l
  rw [ez,div_mul_eq_mul_div,div_le_iff₀ wp,div_mul_eq_mul_div,div_le_iff₀ b] at q
  exact ⟨i,q.trans_eq (by rw [← eq]; ring)⟩

def BranchCases (c : L → ℝ) (g : Packet L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j,c j) X ^ a ≤ traceValue (slot i) (∑ j,c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∃ (I : Type) (M : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (M i)) ∧
      ((Restores c g ∧ ReadsLayers c M) ∨ (Expanding g ∧ Resolves c M)) ∧
      ∀ i, traceValue (M i) (∑ j,c j) X ^ a ≤ traceValue (M i) (∑ j,c j) Y ^ b)

theorem verified_cases {a b : ℕ} (h : Ordinary c g)
    (p : BranchCases c g X Y a b) : Cases c g X Y a b := by
  refine ⟨p.1,fun e => ?_⟩
  obtain ⟨J,T,m,q,f⟩ := p.2 e
  exact ⟨J,T,m,q.imp (fun z => peak_from_layers h z.1 z.2) id,f⟩

variable [DecidableEq L] {w : L → ℝ} {a b : ℕ}
def BranchTests (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g T, Admissible (selected w P) c g T →
      BranchCases c g (T (trim P X)) (T (trim P Y)) a b

theorem split_of_branches (p : BranchTests w X Y a b) : SplitTests w X Y a b := by
  intro P d hp v f T e
  exact verified_cases e.1 (p P hp v f T e)

open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def BranchGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    BranchTests (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem rate_of_branches [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : BranchGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_split_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (k₀ := k₀) (u := u) (v := v) (by
    intro k hk kt
    obtain ⟨f,d,t⟩ := p k hk kt
    exact ⟨f,d,split_of_branches t⟩) hr hab
end RayForms
#print axioms RayForms.ReadsLayers
#print axioms RayForms.peak_from_layers
#print axioms RayForms.BranchCases
#print axioms RayForms.verified_cases
#print axioms RayForms.BranchTests
#print axioms RayForms.split_of_branches
#print axioms RayForms.BranchGrid
#print axioms RayForms.rate_of_branches
