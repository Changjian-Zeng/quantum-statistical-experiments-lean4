import CtStageMix

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open scoped Classical
variable [Fintype D] [DecidableEq D] {k m : ℕ}
local notation "W" => Fin m → D
local notation "U" => Fin k → D
local notation "H" => Unit ⊕ Fin k
open scoped Matrix.Norms.L2Operator
variable [Fintype T] [DecidableEq T] {Z : T → Sq I} {B : D → Sq J}
    {σ : Sq J} {γ ε p ξ : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}
    {A : (Unit ⊕ T) → Set D} {S : (Unit ⊕ T) → (Fin m → D) → Fin (k+1) ↪o Fin m}
    {R : (Fin m → D) → Fin k ↪o Fin m} {F : (Unit ⊕ T) → T → (Fin k → D) → Sq (Fin k → J)}
local notation "G" => Unit ⊕ T

theorem mix_total (h : SlotPrep Y B σ γ ε p z π ρ V)
    (s : ∀ t, Stage Y B z ρ (A t) (S t) R ξ Z (F t))
    (w : T → G → ℝ) (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, ∑ t, w i t = 1)
    (hz : ∀ i, IsQuantumState (diagonal (fun t => (w i t : ℂ)) ⊗ₖ Z i))
    (P : G → U → H → ℝ) (hp : ∀ t v a, 0 ≤ P t v a) (hn : ∀ t v, ∑ a, P t v a = 1)
    (i : T) :
    (∑ u, ∑ t, w i t * ((F t i u).trace.re +
      (1-ξ)*SlotMass (PickMass (z i) (A t) (S t)) (P t) u)) = 1 := by
  obtain ⟨L,hl,_,ht,_⟩ := stage_mix h s w hw hs P hp hn
  have hh := trace_total L hl _ (hz i).2
  simp_rw [ht] at hh
  exact hh

omit [DecidableEq T] [Fintype T] [DecidableEq D] in
theorem prep_lower [Nonempty T] (h : SlotPrep Y B σ γ ε p z π ρ V) : p ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty T›
  have hne : ∃ a, B a * Y i ≠ 0 := by
    by_contra! hn
    have he := h.sum i
    simp [fun a => h.off i a (hn a)] at he
  obtain ⟨a,ha⟩ := hne
  exact (h.lower i a ha).trans
    ((single_le_sum (fun a _ => h.nonneg i a) (mem_univ a)).trans (h.sum i).le)

omit [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] [DecidableEq J] in
theorem range_slots (Y : T → Sq J) (B : D → Sq J) {i j : T}
    (h : LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    {a | B a * Y j ≠ 0} ⊆ {a | B a * Y i ≠ 0} := by
  intro a ha he
  apply ha
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,hx⟩ := h (show (Y j).mulVecLin v ∈ _ from ⟨v,rfl⟩)
  rw [mulVecLin_apply,mulVecLin_apply] at hx
  rw [← mulVec_mulVec,← hx,mulVec_mulVec,he,zero_mulVec,zero_mulVec]

end CentralTargetRates
