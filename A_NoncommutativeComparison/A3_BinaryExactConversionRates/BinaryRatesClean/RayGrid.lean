import RayCases
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def SplitGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    SplitTests (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem form_grid_of_cases {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (hm : HasMeet B) (p : SplitGrid u v hz hy k₀ a b) :
    FormGrid u v hz hy k₀ (fun x y => x^a ≤ y^b) := by
  intro k hk kt
  have nb : Nonempty (chartPacket v hy kt).D := v.nonempty hm
  obtain ⟨f,d,e⟩ := p k hk kt
  exact ⟨f,d,form_of_cases e⟩

theorem rate_of_split_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : SplitGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_from_block_forms hz hy hnz hny h₀ h₁ ha hb hcmp hm (form_grid_of_cases hm p) hr hab


end RayForms
#print axioms RayForms.SplitGrid
#print axioms RayForms.form_grid_of_cases
#print axioms RayForms.rate_of_split_grid
