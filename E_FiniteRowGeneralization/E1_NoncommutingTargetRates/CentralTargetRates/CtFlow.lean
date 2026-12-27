import CtMixTotal
import CtMartReports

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

theorem word_flow (h : SlotPrep Y B σ γ ε p z π ρ V) (hp : 0 < p) (hp' : p ≤ 1)
    (ha : A (.inl ()) = ∅) (ha' : ∀ i a, a ∈ A (.inr i) ↔ B a * Y i ≠ 0)
    (hS : ∀ t, IsPick (A t) (S t)) (s : ∀ t, Stage Y B z ρ (A t) (S t) R ξ Z (F t))
    (w : T → G → ℝ) (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, ∑ t, w i t = 1)
    (hz : ∀ i, IsQuantumState (diagonal (fun t => (w i t : ℂ)) ⊗ₖ Z i))
    (hA : ∀ i j, w i (.inr j) ≠ 0 → A (.inr j) ⊆ A (.inr i))
    {e : ℝ} (he : 0 ≤ e) (he' : ∀ i, 1-e ≤ w i (.inr i)) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    (hf : 2^m * ε^(m-k) ≤ ξ)
    (hc : 8*(4*(1+(m.choose k:ℝ)+m.choose (k+1))*e + 32*ξ/p^k) ≤ 1/((k:ℝ)+1)) :
    let C := fun i => diagonal (fun t => (w i t : ℂ)) ⊗ₖ Z i
    ∃ L : U → CPMap (G × I) (Fin k → J), (∑ u, (L u).krausSum) = 1 ∧
      (∀ i u, SlotTensor (B ∘ u) * (L u).apply (C i) = (L u).apply (C i)) ∧
      (∀ i u, ((L u).apply (C i)).trace.re = law (π i) k u) ∧
      ∀ i u, ‖(L u).apply (C i) - (law (π i) k u : ℂ) • SlotTensor (ρ i ∘ u)‖ ≤ 16*ξ := by
  obtain ⟨P,hn,ht,hq⟩ := correct_reports h hp hp' A ha ha' S hS R w hw hs hA he he'
    hx hx' hf hc (fun t i u => (F t i u).trace.re)
    (fun t i u => posSemidef_trace_re_nonneg ((s t).pos i u))
    (fun t i u hu => by rw [(s t).off i u hu,trace_zero,Complex.zero_re])
    (fun t => (s t).tr) (mix_total h s w hw hs hz)
  obtain ⟨L,hl,hL,htr,hd⟩ := stage_mix h s w hw hs P hn ht
  exact ⟨L,hl,hL,fun i u => (htr i u).trans (hq i u),
    fun i u => by rw [← hq i u]; exact hd i u⟩

end CentralTargetRates
