import AnchorEigen
import AnchorEnlarge
import AnchorCharacterSignals

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000


variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}


def leftAct (ν : A →ₐ[ℝ] ℝ) (a : A) : ν.toLinearMap.ker →ₗ[ℝ] ν.toLinearMap.ker where
  toFun := act ν a
  map_add' v w := Subtype.ext (mul_add a v.val w.val)
  map_smul' c v := Subtype.ext (mul_smul_comm c a v.val)

theorem positive_state (b : OrderBase K e) (m : MultCone ν S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q) :
    ∃ ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      ∀ a v, ℓ (act ν a v) = ℓ (act ν a e) * ℓ v := by
  apply span_state b span (leftAct ν) _ m.stable
  · intro a d v
    change act ν a (act ν d v) = act ν d (act ν a v)
    rw [← act_mul,← act_mul,mul_comm]
  · exact fun a d v => Subtype.ext (sub_mul a d v.val)

theorem failed_state (b : OrderBase K e) (m : MultCone ν S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (bad : ∀ z ∈ S, z ≠ 0 → act ν z w ∉ K) :
    ∃ ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      (∀ a v, ℓ (act ν a v) = ℓ (act ν a e) * ℓ v) ∧ ℓ w ≤ 0 := by
  obtain ⟨ℓ,h,p,c⟩ := positive_state (excess_base b m bad) (excess_cone m w) span
  have t := p _ (neg_excess b m w)
  rw [map_neg,neg_nonneg] at t
  exact ⟨ℓ,h,fun _ hv => p _ (subset_excess m w hv),c,t⟩

theorem failed_signals (b : OrderBase K e) (m : MultCone ν S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (bad : ∀ z ∈ S, z ≠ 0 → act ν z w ∉ K) : Signals ν S K e w := by
  obtain ⟨ℓ,h,p,c,t⟩ := failed_state b m span bad
  exact signals_of_char ν e ℓ h c (fun a ha => p _ (m.stable a ha _ b.unit)) p t

theorem auxiliary_of_tests (b : OrderBase K e) (m : MultCone ν S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (reject : ¬ Signals ν S K e w) : ∃ z ∈ S, z ≠ 0 ∧ act ν z w ∈ K := by
  by_contra! h
  exact reject (failed_signals b m span h)

end AnchorRates
#print axioms AnchorRates.leftAct
#print axioms AnchorRates.positive_state
#print axioms AnchorRates.failed_state
#print axioms AnchorRates.failed_signals
#print axioms AnchorRates.auxiliary_of_tests

