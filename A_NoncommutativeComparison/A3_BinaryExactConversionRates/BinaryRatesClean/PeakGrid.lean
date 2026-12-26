import CommonPeak
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

variable [Fintype L] [DecidableEq L] {w : L → ℝ}

def MatrixTests (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g T, Admissible (selected w P) c g T →
      ∃ (I : Type) (M : I → ∀ W : Packet {i // P i}, Sq W.D),
        (∀ i W, (M i W).PosSemidef) ∧
        (∀ i, EvalLaw (∑ j,c j) (traceValue (M i) (∑ j,c j))) ∧ CommonPeak c g M ∧
        ∀ i, traceValue (M i) (∑ j,c j) (T (trim P X)) ^ a ≤
          traceValue (M i) (∑ j,c j) (T (trim P Y)) ^ b

theorem matrix_form_tests [Nonempty Y.D] {a b : ℕ}
    (h : MatrixTests w X Y a b) : FormTests w X Y (fun x y => x^a ≤ y^b) := by
  intro P d hp c v T e
  obtain ⟨I,M,ps,ev,top,test⟩ := h P hp c v T e
  have ne : Nonempty (T (trim P Y)).D := by
    rcases e.2 with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact ‹Nonempty Y.D›
  exact common_blocks e.1 ps ev top _ _ a b test

open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def MatrixGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    MatrixTests (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem form_grid_of_matrix {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (hm : HasMeet B) (p : MatrixGrid u v hz hy k₀ a b) :
    FormGrid u v hz hy k₀ (fun x y => x^a ≤ y^b) := by
  intro k hk kt
  have nb : Nonempty (chartPacket v hy kt).D := v.nonempty hm
  obtain ⟨f,d,e⟩ := p k hk kt
  exact ⟨f,d,matrix_form_tests e⟩

theorem rate_of_matrix_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : MatrixGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_from_block_forms hz hy hnz hny h₀ h₁ ha hb hcmp hm (form_grid_of_matrix hm p) hr hab

end PeakForms
#print axioms PeakForms.MatrixTests
#print axioms PeakForms.matrix_form_tests
#print axioms PeakForms.MatrixGrid
#print axioms PeakForms.form_grid_of_matrix
#print axioms PeakForms.rate_of_matrix_grid
