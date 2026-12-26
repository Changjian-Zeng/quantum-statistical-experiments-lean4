import Mathlib

noncomputable section

open Filter Set Topology

namespace AnchorRates

theorem anchor_projection {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {K : Set F} (ck : IsCompact K) {P : E → F → Prop}
    (cl : IsClosed {a : E × F | P a.1 a.2}) :
    IsClosed {x | ∃ y ∈ K, P x y} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck
  have hp : IsClosed {a : E × K | P a.1 a.2.val} :=
    cl.preimage (show Continuous (fun a : E × K => (a.1, a.2.val)) by fun_prop)
  have he : {x | ∃ y ∈ K, P x y} = Prod.fst '' {a : E × K | P a.1 a.2.val} := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨z, y⟩, h, rfl⟩
      exact ⟨y.val, y.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem anchor_average {K : Set E} (nk : K.Nonempty) (ck : IsCompact K)
    (vk : Convex ℝ K) (A : E →ₗ[ℝ] E) (ca : Continuous A)
    (stay : ∀ x ∈ K, A x ∈ K) : ∃ x ∈ K, A x = x := by
  obtain ⟨b, hb⟩ := nk
  let z : ℕ → E := fun n => A^[n] b
  have step (n : ℕ) : A (z n) = z (n + 1) :=
    (Function.iterate_succ_apply' A n b).symm
  have hz (n : ℕ) : z n ∈ K := by
    induction n with
    | zero => exact hb
    | succ n ih => rw [← step]; exact stay _ ih
  let S : Set ℝ := {r | ∃ x ∈ K, ∃ y ∈ K, A x - x = r • (y - b)}
  have hs : IsClosed S := by
    unfold S
    apply anchor_projection ck
    apply anchor_projection ck
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have h0 : (0 : ℝ) ∈ S := by
    apply hs.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    refine Eventually.of_forall fun n => ?_
    let r : ℝ := 1 / ((n : ℝ) + 1)
    let a := ∑ i ∈ Finset.range (n + 1), r • z i
    have hsum : (∑ _i ∈ Finset.range (n + 1), r) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [Nat.cast_add, Nat.cast_one, r]
      field_simp
    have ha : a ∈ K :=
      vk.sum_mem (fun _ _ => by unfold r; positivity) hsum (fun i _ => hz i)
    refine ⟨a, ha, z (n + 1), hz _, ?_⟩
    change A a - a = r • (z (n + 1) - z 0)
    unfold a
    rw [map_sum, ← Finset.sum_sub_distrib]
    simp_rw [map_smul, step, ← smul_sub]
    rw [← Finset.smul_sum, Finset.sum_range_sub]
  obtain ⟨x, hx, y, _, he⟩ := h0
  rw [zero_smul, sub_eq_zero] at he
  exact ⟨x, hx, he⟩

end AnchorRates

#print axioms AnchorRates.anchor_projection
#print axioms AnchorRates.anchor_average

