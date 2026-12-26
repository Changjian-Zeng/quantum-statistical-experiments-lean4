import AnchorState
import AnchorCharacter

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]

structure MultCone (ν : A →ₐ[ℝ] ℝ) (S : Set A) (K : Set ν.toLinearMap.ker) : Prop where
  zero : (0 : A) ∈ S
  one : (1 : A) ∈ S
  add : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S
  smul : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ S → a • x ∈ S
  mul : ∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S
  stable : ∀ a ∈ S, ∀ v ∈ K, act ν a v ∈ K

def excess (ν : A →ₐ[ℝ] ℝ) (K : Set ν.toLinearMap.ker) (S : Set A)
    (w : ν.toLinearMap.ker) : Set ν.toLinearMap.ker :=
  {v | ∃ z ∈ S, v + act ν z w ∈ K}

variable {ν : A →ₐ[ℝ] ℝ} {e : ν.toLinearMap.ker} {K : Set ν.toLinearMap.ker} {S : Set A}

theorem subset_excess (m : MultCone ν S K) (w : ν.toLinearMap.ker) : K ⊆ excess ν K S w := by
  intro v hv
  refine ⟨0, m.zero, ?_⟩
  rw [show act ν 0 w = 0 from map_zero (actionMap ν w), add_zero]
  exact hv

theorem neg_excess (b : OrderBase K e) (m : MultCone ν S K) (w : ν.toLinearMap.ker) :
    -w ∈ excess ν K S w := by
  refine ⟨1, m.one, ?_⟩
  rw [show act ν 1 w = w from Subtype.ext (one_mul w.val), neg_add_cancel]
  exact b.zero

theorem excess_base (b : OrderBase K e) (m : MultCone ν S K) {w : ν.toLinearMap.ker}
    (bad : ∀ z ∈ S, z ≠ 0 → act ν z w ∉ K) : OrderBase (excess ν K S w) e := by
  refine ⟨subset_excess m w b.zero, ?_, ?_, subset_excess m w b.unit, ?_, ?_⟩
  · rintro x y ⟨z, hz, hx⟩ ⟨t, ht, hy⟩
    refine ⟨z + t, m.add hz ht, ?_⟩
    rw [show act ν (z + t) w = act ν z w + act ν t w from map_add (actionMap ν w) z t,
      add_add_add_comm]
    exact b.add hx hy
  · rintro a x ha ⟨z, hz, hx⟩
    refine ⟨a • z, m.smul ha hz, ?_⟩
    rw [show act ν (a • z) w = a • act ν z w from map_smul (actionMap ν w) a z, ← smul_add]
    exact b.smul ha hx
  · rintro ⟨z, hz, ht⟩
    by_cases h : z = 0
    · rw [h, show act ν 0 w = 0 from map_zero (actionMap ν w), add_zero] at ht
      exact b.proper ht
    · have hp := b.add b.unit ht
      rw [← add_assoc, add_neg_cancel, zero_add] at hp
      exact bad z hz h hp
  · intro v
    obtain ⟨a, ha⟩ := b.bound v
    exact ⟨a, subset_excess m w ha⟩

theorem excess_cone (m : MultCone ν S K) (w : ν.toLinearMap.ker) :
    MultCone ν S (excess ν K S w) := by
  refine ⟨m.zero, m.one, m.add, m.smul, m.mul, ?_⟩
  rintro a ha v ⟨z, hz, hv⟩
  refine ⟨a * z, m.mul ha hz, ?_⟩
  rw [act_mul, show act ν a v + act ν a (act ν z w) = act ν a (v + act ν z w) from
    Subtype.ext (mul_add a v.val (act ν z w).val).symm]
  exact m.stable a ha _ hv

end AnchorRates

#print axioms AnchorRates.MultCone
#print axioms AnchorRates.excess
#print axioms AnchorRates.subset_excess
#print axioms AnchorRates.neg_excess
#print axioms AnchorRates.excess_base
#print axioms AnchorRates.excess_cone
