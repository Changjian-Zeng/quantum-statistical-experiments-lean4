import CtResetNormalize
import CtLift

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] [Nonempty J]
    {X : T → Sq I}

theorem restore_words (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) :
    ∃ b : ℕ, 0 < b ∧ ∃ H D₀ : ℝ, 1 ≤ H ∧ 1 ≤ D₀ ∧
    ∀ {σ : Sq J} {γ ε p : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}
      {B : D → Sq J}, Slots Y B → SlotPrep Y B σ γ ε p z π ρ V →
    0 < γ → γ < 1 → 0 < p → ∀ (k : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (Z : T → Sq G) (P : (Fin k → D) → CPMap G (Fin k → J)),
      (∀ i, IsQuantumState (Z i)) → (∑ u, (P u).krausSum) = 1 →
      (∀ i u, SlotTensor (B ∘ u) * (P u).apply (Z i) = (P u).apply (Z i)) →
      (∀ i u, ((P u).apply (Z i)).trace.re = law (π i) k u) →
      (∀ i u, (∀ j, B (u j) * Y i ≠ 0) →
        ‖(P u).apply (Z i) - (law (π i) k u : ℂ) • SlotTensor (ρ i ∘ u)‖ ≤
          p^k*(γ/D₀)^k/H) →
      Exact (fun i => tensorPowerMat (X i) b ⊗ₖ Z i) (fun i => tensorPowerMat (V i) k) := by
  obtain ⟨b,hb,H,hH,hw⟩ := source_word_absorption (J := J) hx hi
  have hD : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  refine ⟨b,hb,H,Fintype.card J,hH,hD,?_⟩
  intro σ γ ε p z π ρ V B hs h hγ hγ' hp k G _ _ Z P hz hP hf ht he
  obtain ⟨Q,hQ,hq⟩ := instrument_tensor P hP (Fin b → I)
  let R (i : T) (u : Fin k → D) := law (π i) k u •
    SlotTensor (fun j => LocalDepol γ (SlotWhite (B (u j))) (ρ i (u j)))
  have hR : (fun i => tensorPowerMat (V i) k) = fun i => ∑ u, R i u :=
    funext fun i => target_words h i k
  rw [hR]
  refine channel_branches Q hQ _ R ?_
  intro u
  let r := (γ/(Fintype.card J : ℝ))^k / H
  have hr : 0 ≤ r := by
    unfold r
    have : 0 < H := by linarith
    positivity
  choose A ha ha' hh hc using fun i => normalize_word h hp i u ((P u).apply (Z i)) hr
    ((P u).apply_posSemidef (hz i).1) (hf i u) (ht i u)
    (fun hl => by unfold r; rw [← mul_div_assoc]; exact he i u hl)
  obtain ⟨Φ,hΦ⟩ := hw (E := B ∘ u) (d := fun j => SlotDim (B (u j)))
    hγ hγ' (by positivity) (fun j => (slot_dims hs _).1) (fun j => (slot_dims hs _).2)
    (fun j => dim_trace (slot_positive hs _)) (fun j => hs.adj _) (fun j => hs.idem _)
    A (fun i => ρ i ∘ u) ha (fun i j => h.state i _) ha' (fun i j => h.fixed i _) hc
  refine ⟨Φ,fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [hq,hh,kronecker_smul,CPTPMap.apply_smul,hΦ,Complex.coe_smul]
  rfl

end CentralTargetRates
