import SignReduction

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid WordFixed RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r R : ℝ} {k₀ a b : ℕ}

def FormGrid (u : Charts Z) (v : Charts Y)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (k₀ : ℕ) (p : ℝ → ℝ → Prop) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k,
    ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
      FormTests (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) p

theorem form_blocks {u : Charts Z} {v : Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)}
    (p : FormGrid u v hz hy k₀ (fun x y => x^a ≤ y^b)) :
    BlockReadings u v hz hy a b k₀ := by
  intro k h hk f rd
  obtain ⟨_,_,t⟩ := p k h hk
  exact form_check (slots_open hk) t f rd

theorem form_power {u : Charts Z} {v : Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)}
    (p : FormGrid u v hz hy k₀ (fun x y => x ≤ y^R)) :
    PowerReadings u v hz hy R k₀ := by
  intro k h hk f rd
  obtain ⟨_,_,t⟩ := p k h hk
  exact form_check (slots_open hk) t f rd

theorem rate_from_forms [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z Y R) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y}
    (p : FormGrid u v hz hy k₀ (fun x y => x ≤ y^R))
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z Y) r :=
  rate_from_power hz hy hnz hny h₀ h₁ sq hm (form_power p) hr lt

theorem rate_from_block_forms [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y}
    (p : FormGrid u v hz hy k₀ (fun x y => x^a ≤ y^b))
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r :=
  rate_of_readings hz hy hnz hny h₀ h₁ ha hb hcmp hm (form_blocks p) hr hab

end CongruentForms
#print axioms CongruentForms.FormGrid
#print axioms CongruentForms.form_blocks
#print axioms CongruentForms.form_power
#print axioms CongruentForms.rate_from_forms
#print axioms CongruentForms.rate_from_block_forms
