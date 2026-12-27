import CtMartKernel

namespace CentralTargetRates
open Finset QuantumCommon

scoped notation "OtherMass" => (fun {D T : Type} [Fintype D] [DecidableEq D]
    [Fintype T] [DecidableEq T] {k : ℕ}
    (M : T → T → (Fin k → D) → D → ℝ) (P : T → (Fin k → D) → (Unit ⊕ Fin k) → ℝ)
    (i : T) (u : Fin k → D) => ∑ t ∈ univ.erase i, SlotMass (M i t) (P t) u)

scoped notation "Gain" => (fun {D T : Type} [Fintype D] {k : ℕ}
    (p : T → D → ℝ) (g : T → (Fin k → D) → ℝ) (t : T) => Offset (p t) (g t))

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] {k : ℕ}
local notation "W" => Fin k → D
local notation "A" => Unit ⊕ Fin k
local notation "F" => T → W → ℝ

variable (M : T → T → (Fin k → D) → D → ℝ)

theorem other_linear (p : T → D → ℝ) :
    ∃ L : (F) →ₗ[ℝ] (F), ∀ g, L g = OtherMass M (Gain p g) := by
  choose L hL using fun i t => slot_linear (M i t)
  choose G hG using fun t => offset_linear (k := k) (p t)
  refine ⟨{toFun := fun g => OtherMass M (Gain p g), map_add' := ?_, map_smul' := ?_},
    fun _ => rfl⟩
  · intro f g
    funext i u
    change (∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) ((f+g) t)) u) = _
    simp only [Pi.add_apply]
    change (∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) (f t + g t)) u) =
      (∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) (f t)) u) +
      ∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) (g t)) u
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← hG,map_add,slot_mass_add,hG,hG]
  · intro c g
    funext i u
    change (∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) (c • g t)) u) =
      c * ∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) (g t)) u
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← hG,map_smul,← hL,map_smul,hL,hG,Pi.smul_apply,smul_eq_mul]

theorem other_total (p : T → D → ℝ) (hs : ∀ i, ∑ a, p i a = 1)
    (g : F) (i : T) : (∑ u, OtherMass M (Gain p g) i u) = 0 := by
  change (∑ u, ∑ t ∈ univ.erase i, SlotMass (M i t) (Offset (p t) (g t)) u) = 0
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  rw [slot_total]
  exact sum_eq_zero fun v _ => sum_eq_zero fun z _ => by rw [offset_total _ _ _ (hs t),mul_zero]

omit [Fintype T] [DecidableEq T] in
theorem route_bound (hM : ∀ i t v z, 0 ≤ M i t v z)
    (P : W → A → ℝ) {B : ℝ} (hP : ∀ v a, |P v a| ≤ B) (i t : T) (u : W) :
    |SlotMass (M i t) P u| ≤ (∑ a, ∑ v, ∑ z, Route (M i t) u a v z) * B := by
  dsimp only
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  have h : 0 ≤ Route (M i t) u a v z := by dsimp only; split; exact hM _ _ _ _; exact le_rfl
  rw [abs_mul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hP v a) h

theorem other_bound (hM : ∀ i t v z, 0 ≤ M i t v z)
    (p : T → D → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {ε : ℝ} (hR : ∀ i u a, (∑ t ∈ univ.erase i, ∑ v, ∑ z, Route (M i t) u a v z) ≤
      ε * law (p i) k u)
    (g : F) (i : T) (u : W) :
    |OtherMass M (Gain p g) i u| ≤ 2 * ((k:ℝ)+1) * ε * ‖g‖ * law (p i) k u := by
  have hc (t : T) (v : W) : |g t v| ≤ ‖g‖ :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ v).trans (norm_le_pi_norm g t))
  have he (t : T) (v : W) (a : A) : |Offset (p t) (g t) v a| ≤ 2 * ‖g‖ :=
    offset_bound _ _ v (hp t) (hs t) (hc t) a
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ univ.erase i, (∑ a, ∑ v, ∑ z, Route (M i t) u a v z) * (2 * ‖g‖) :=
      sum_le_sum fun t _ => route_bound M hM _ (he t) i t u
    _ ≤ (∑ _ : A, ε * law (p i) k u) * (2 * ‖g‖) := by
      rw [← sum_mul,sum_comm]
      exact mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => hR i u a) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

end CentralTargetRates
