import PacketMixture
import PeakRepresentation
import PacketExponential
import LiftTangent

noncomputable section
namespace PacketSystems
open JointGrid CongruentForms QuantumCommon OrderFamily Real
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {X Y : States T} {R : ℝ}

def tangent_tests (X Y : States T) (R : ℝ) : Prop :=
  ∀ (i : T) (D : Packet T → ℝ), Tangent i D → R * D Y.val.val ≤ D X.val.val

def peak_tests (X Y : States T) (R : ℝ) : Prop :=
  ∀ (i : T) (c : T → ℝ) (G : Packet T → ℝ), c i = 1 → (∑ j, c j) = 0 →
    (∀ j, j ≠ i → c j ≤ 0) → Peak c G → R * log (G Y.val.val) ≤ log (G X.val.val)

theorem comparison_of_extensions (lo : lowerTables X.val.val Y.val.val R)
    (up : ∀ i, upperTables i X.val.val Y.val.val R)
    (tg : tangent_tests X Y R) (pk : peak_tests X Y R)
    (f : States T → ℝ) (hf : Stable X f) : R * f Y ≤ f X := by
  rcases trichotomy hf with hp|hl|⟨a,ha,he⟩
  · obtain ⟨i,c,G,u,hu,hi,hs,hc,g,e⟩ := PeakExtension.peak_representation hf hp
    have v := pk i c G hi hs hc g
    rw [e,e,← mul_div_assoc] at v
    exact (div_le_div_iff_of_pos_right hu).mp v
  · obtain ⟨i,D,hD,e⟩ := Lift.affine_tangent hf hl
    rw [← e,← e]
    exact tg i D hD
  exact Lift.exponential_comparison hf ha he lo up

end PacketSystems
