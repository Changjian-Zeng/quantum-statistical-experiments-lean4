import CtTrimReady
import CtStage

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal Classical

variable {I J T D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D] {X : T → Sq I} {Y : T → Sq J} {B : D → Sq J}
  {σ : Sq J} {γ ε p : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}
  {m k l : ℕ}

local notation "W" => Fin m → D
local notation "U" => Fin k → D

theorem trim_stage_word (h : SlotPrep Y B σ γ ε p z π ρ V)
    {R : W → Fin k ↪o Fin m} (hR : IsFrequent l R) (i : T) (w : W)
    (hi : ∃ j, B (w (R w j)) * Y i = 0) :
    law (z i) m w ≤ (2:ℝ)^m * ε^l := by
  let A : Set D := {d | B d * Y i ≠ 0}
  have H := frequent_illegal (z i) (fun a => (h.mass i a).le) (h.total i) A (ε := ε)
    (by simpa only [A,Set.mem_ofPred_eq,ne_eq,not_not] using h.loss i) hR
    (fun v => v = w) (by rintro _ rfl; simpa only [A,Set.mem_ofPred_eq,ne_eq,not_not] using hi)
  simpa only [sum_ite_eq',mem_univ,ite_true] using H

theorem trim_stage_rare (h : SlotPrep Y B σ γ ε p z π ρ V)
    {R : W → Fin k ↪o Fin m} (hR : IsFrequent l R) (A : Set D) (i : T) (w : W)
    (hi : ∃ j, B (w (R w j)) * Y i = 0) :
    (((ite (MainWord A k w) 0 (law (z i) m w) : ℝ) : ℂ) •
      SlotTensor (ρ i ∘ (w ∘ R w))).trace.re ≤ (2:ℝ)^m * ε^l := by
  have hε := h.small.1
  rw [trace_smul,(slot_tensor_state (ρ i ∘ (w ∘ R w)) (fun _ => h.state i _)).2,smul_eq_mul,mul_one,Complex.ofReal_re]
  split
  · positivity
  exact trim_stage_word h hR i w hi

omit [DecidableEq D] in
theorem trim_stage_fix (h : SlotPrep Y B σ γ ε p z π ρ V)
    (i : T) (u : U) (r : ℂ) :
    SlotTensor (B ∘ u) * (r • SlotTensor (ρ i ∘ u)) = r • SlotTensor (ρ i ∘ u) := by
  simp only [Matrix.mul_smul,slot_tensor_mul,Function.comp_def,h.fixed]

theorem make_stage [Fintype T] [Nonempty D] (hx : ∀ i, IsQuantumState (X i))
    (hpos : 0 < freeRate X Y) (hb : Slots Y B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ b₀ : ℕ,
      ∀ {σ γ ε p z π ρ V}, SlotPrep Y B σ γ ε p z π ρ V →
      ∀ {n m k l : ℕ}, 1 ≤ n → plainBlocks X (mixedRows Y σ (1-ε)) n m →
      ∀ {δ ξ : ℝ}, 0 < δ → 0 < ξ → C^n * √((2:ℝ)^m * ε^l) ≤ δ →
      (Fintype.card D:ℝ)^m * (2*δ) ≤ ξ → ξ ≤ 1 →
      ∀ (A : Set D) (S : (Fin m → D) → Fin (k+1) ↪o Fin m)
        (R : (Fin m → D) → Fin k ↪o Fin m), IsFrequent l R →
      ∃ F, Stage Y B z ρ A S R ξ
        (fun i => tensorPowerMat (X i) b₀ ⊗ₖ tensorPowerMat (X i) n) F := by
  obtain ⟨C,hC,ht⟩ := trim_ready X hx
  obtain ⟨b,_,hu⟩ := trim_backup hx hpos hb
  refine ⟨C,hC,b,?_⟩
  intro σ γ ε p z π ρ V h n m k l hn hm δ ξ hd hξ hc hsize hle A S R hR
  have hε := h.small.1
  obtain ⟨P,hP,hp⟩ := read_words hb h.cut hm
  obtain ⟨Q,hQ,hq,hq',hm'⟩ := split_paths P hP h.state hp A S R
  obtain ⟨N,hN,_,hv⟩ := hu k
  obtain ⟨τ,hτ,hτ'⟩ := trim_slot_states hb k
  let bad := fun u : Fin k → D => univ.filter fun i => ∃ j, B (u j) * Y i = 0
  have hr (w : Fin m → D) (i : T) (hi : i ∈ bad (w ∘ R w)) :
      ((Q w).apply (tensorPowerMat (X i) n)).trace.re ≤ (2:ℝ)^m * ε^l := by
    rw [hq]
    exact trim_stage_rare h hR A i w (mem_filter.mp hi).2
  obtain ⟨F,hf,hf',ho,hclose,hbuild⟩ := ht n hn _ _ _ (fun w => w ∘ R w) bad Q hQ
    _ (by positivity) hr δ ξ hd hc (by simpa using hsize) hle
    (fun u => SlotTensor (B ∘ u)) τ (slot_projection hb) hτ hτ'
    (fun i u => by rw [hq']; exact trim_stage_fix h i u _) _
    (fun i => tensorPowerMat (X i) b) (fun i => tensorPowerMat_isQuantumState (hx i) b)
    N hN (fun u i hi => hv i u (mem_filter.mp hi).2)
  have hle' : 4*ξ ≤ 8*ξ := by linarith
  refine ⟨F,hf,hf',fun i u hi => ho u i (mem_filter.mpr ⟨mem_univ i,hi⟩),?_,?_,?_⟩
  · intro i u
    have h' := (hclose i u).norm
    rw [hq'] at h'
    exact h'.trans hle'
  · intro i u
    have h' := (hclose i u).tr
    rw [hq',trace_smul,(slot_tensor_state (ρ i ∘ u) (fun _ => h.state i _)).2,smul_eq_mul,
      mul_one,Complex.ofReal_re] at h'
    exact h'.trans hle'
  intro q hq₀ hq₁
  obtain ⟨M,hM,ha⟩ := hm' q hq₀ hq₁
  obtain ⟨L,hL,hl,_,_⟩ := hbuild M hM (fun i u => by rw [ha]; exact trim_stage_fix h i u _)
  refine ⟨L,hL,fun u i => ?_⟩
  rw [hl,ha,smul_smul,Complex.ofReal_mul,add_comm]

end CentralTargetRates
