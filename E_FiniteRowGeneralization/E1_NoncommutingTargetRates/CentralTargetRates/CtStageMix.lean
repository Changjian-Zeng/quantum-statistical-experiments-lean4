import CtAccuracy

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

theorem stage_mix (h : SlotPrep Y B σ γ ε p z π ρ V)
    (s : ∀ t, Stage Y B z ρ (A t) (S t) R ξ Z (F t))
    (w : T → G → ℝ) (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, ∑ t, w i t = 1)
    (P : G → U → H → ℝ) (hp : ∀ t v a, 0 ≤ P t v a) (hn : ∀ t v, ∑ a, P t v a = 1) :
    let C := fun i => diagonal (fun t => (w i t : ℂ)) ⊗ₖ Z i
    let q := fun i u => ∑ t, w i t * ((F t i u).trace.re +
      (1-ξ)*SlotMass (PickMass (z i) (A t) (S t)) (P t) u)
    ∃ L : U → CPMap (G × I) (Fin k → J), (∑ u, (L u).krausSum) = 1 ∧
      (∀ i u, SlotTensor (B ∘ u) * (L u).apply (C i) = (L u).apply (C i)) ∧
      (∀ i u, ((L u).apply (C i)).trace.re = q i u) ∧
      ∀ i u, ‖(L u).apply (C i) - (q i u : ℂ) • SlotTensor (ρ i ∘ u)‖ ≤ 16*ξ := by
  choose M hm hm' using fun t => (s t).build (P t) (hp t) (hn t)
  obtain ⟨L,hl,hl'⟩ := flag_channel M hm
  have hf (i : T) (u : U) :
      SlotTensor (B ∘ u) * SlotTensor (ρ i ∘ u) = SlotTensor (ρ i ∘ u) := by
    simp only [slot_tensor_mul,Function.comp_def,h.fixed]
  have ha (i : T) (u : U) : IsQuantumState (SlotTensor (ρ i ∘ u)) :=
    slot_tensor_state _ (fun j => h.state i (u j))
  dsimp only
  refine ⟨L,hl,?_,?_,?_⟩
  · intro i u
    rw [hl',Matrix.mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hm',Matrix.mul_smul,Matrix.mul_add,(s t).fixed,Matrix.mul_smul,hf]
  · intro i u
    rw [hl',Matrix.trace_sum,Complex.re_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hm',trace_smul,trace_add,trace_smul,(ha i u).2]
    simp [smul_eq_mul]
  intro i u
  rw [hl']
  simp_rw [hm']
  exact flag_accuracy (w i) (hw i) (hs i) _ (ha i u)
    (fun t => F t i u) (fun t => TailMass (z i) (A t) R u)
    (fun t => (1-ξ)*SlotMass (PickMass (z i) (A t) (S t)) (P t) u)
    (fun t => (s t).dist i u) (fun t => (s t).tr i u)

end CentralTargetRates
