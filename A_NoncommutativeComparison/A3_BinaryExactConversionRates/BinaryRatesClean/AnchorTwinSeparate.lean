import AnchorEigen
import AnchorTwinEdge

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000


variable {A : Type*} [CommRing A] [Algebra ℝ A] {p q : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set (twin p q)} {e w : twin p q}


def twinLeft (p q : A →ₐ[ℝ] ℝ) (a : A) : twin p q →ₗ[ℝ] twin p q where
  toFun := twinAct p q a
  map_add' v w := Subtype.ext (mul_add a v.val w.val)
  map_smul' c v := Subtype.ext (mul_smul_comm c a v.val)

theorem twin_positive_state (b : OrderBase K e) (m : TwinCone p q S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q) :
    ∃ ℓ : twin p q →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      ∀ a v, ℓ (twinAct p q a v) = ℓ (twinAct p q a e) * ℓ v := by
  apply span_state b span (twinLeft p q) _ m.stable
  · intro a d v
    change twinAct p q a (twinAct p q d v) = twinAct p q d (twinAct p q a v)
    rw [← twinAct_mul,← twinAct_mul,mul_comm]
  · exact fun a d v => Subtype.ext (sub_mul a d v.val)

theorem twin_failed_state (b : OrderBase K e) (m : TwinCone p q S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (bad : ∀ z ∈ S, z ≠ 0 → twinAct p q z w ∉ K) :
    ∃ ℓ : twin p q →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      (∀ a v, ℓ (twinAct p q a v) = ℓ (twinAct p q a e) * ℓ v) ∧ ℓ w ≤ 0 := by
  obtain ⟨ℓ,h,pos,c⟩ := twin_positive_state (twin_base b m bad) (twin_cone m w) span
  have t := pos _ (twin_neg b m w)
  rw [map_neg,neg_nonneg] at t
  exact ⟨ℓ,h,fun _ hv => pos _ (twin_subset m w hv),c,t⟩

theorem twin_failed_signals (b : OrderBase K e) (m : TwinCone p q S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (bad : ∀ z ∈ S, z ≠ 0 → twinAct p q z w ∉ K) : TwinSignals p q S K e w := by
  obtain ⟨ℓ,h,pos,c,t⟩ := twin_failed_state b m span bad
  exact twin_signals_of_char p q e ℓ h c (fun a ha => pos _ (m.stable a ha _ b.unit)) pos t

theorem twin_auxiliary_of_tests (b : OrderBase K e) (m : TwinCone p q S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (reject : ¬ TwinSignals p q S K e w) : ∃ z ∈ S, z ≠ 0 ∧ twinAct p q z w ∈ K := by
  by_contra! h
  exact reject (twin_failed_signals b m span h)

theorem twin_auxiliary_of_edge (b : OrderBase K e) (m : TwinCone p q S K)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    {u : A} (hu : u ∈ S) (up : p u = 1) (uq : q u = 1)
    (he : e.val = 1 - u^2) (edge : TwinEdge K u w)
    (reject : ¬ TwinTests p q S K u w) : ∃ z ∈ S, z ≠ 0 ∧ twinAct p q z w ∈ K :=
  twin_auxiliary_of_tests b m span fun sig => reject (twin_tests hu up uq he edge sig)

end AnchorRates
#print axioms AnchorRates.twinLeft
#print axioms AnchorRates.twin_positive_state
#print axioms AnchorRates.twin_failed_state
#print axioms AnchorRates.twin_failed_signals
#print axioms AnchorRates.twin_auxiliary_of_tests
#print axioms AnchorRates.twin_auxiliary_of_edge

