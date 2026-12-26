import AnchorBoundShift
import AnchorCharacterNormalization

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {S : Set A}
  {e : ν.toLinearMap.ker} {u : ℝ → A} {x : A}

theorem bound_center (b : OrderSeed K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (pos : ∃ C : ℝ, C • e - act ν (u 1) e ∈ K)
    (neg : ∃ C : ℝ, C • e - act ν (u (-1)) e ∈ K)
    (hx : Brackets ν K u x) :
    ShiftBound K e (centered ν x).val ∧ ShiftBound K e (-(centered ν x).val) := by
  rw [centered_val, bracket_anchor sh hx, one_smul]
  obtain ⟨l, r, lo, hi⟩ := hx
  constructor
  · refine bound_trans b (bound_up b m sh us pos r) ?_
    rwa [sub_sub_sub_cancel_right]
  · refine bound_trans b (bound_down b m sh us neg l) ?_
    rwa [neg_sub, sub_sub_sub_cancel_left]

theorem bound_base (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (bz : ∀ z ∈ S, z ≠ 0 → ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z))
    (add : ∀ {v w}, v ∈ K → w ∈ K → v + w ∈ K)
    (smul : ∀ {a : ℝ} {v}, 0 ≤ a → v ∈ K → a • v ∈ K)
    (proper : -e ∉ K)
    (pos : ∃ C : ℝ, C • e - act ν (u 1) e ∈ K)
    (neg : ∃ C : ℝ, C • e - act ν (u (-1)) e ∈ K) : OrderBase K e := by
  obtain ⟨v, hv, ev⟩ := sh.nonneg 1 zero_le_one
  have hu : e ∈ K := (show v = e from Subtype.ext (ev.trans sh.unit.symm)) ▸ hv
  let b : OrderSeed K e := ⟨add, smul, hu⟩
  have aux (z : A) (hz : z ∈ S) :
      ShiftBound K e (centered ν z).val ∧ ShiftBound K e (-(centered ν z).val) := by
    by_cases h : z = 0
    · rw [h, map_zero, Submodule.coe_zero, neg_zero]
      exact ⟨bound_zero b, bound_zero b⟩
    obtain ⟨c, hc, hcz⟩ := bz z hz h
    obtain ⟨x, y⟩ := bound_center b m sh us pos neg hcz
    have l := bound_smul b x (inv_nonneg.mpr hc.le)
    have r := bound_smul b y (inv_nonneg.mpr hc.le)
    rw [map_smul, Submodule.coe_smul, inv_smul_smul₀ hc.ne'] at l
    rw [map_smul, Submodule.coe_smul, smul_neg, inv_smul_smul₀ hc.ne'] at r
    exact ⟨l, r⟩
  refine ⟨seed_zero b, add, smul, hu, proper, ?_⟩
  intro w
  obtain ⟨p, hp, q, hq, eq⟩ := span w.val
  have g := bound_add b (aux p hp).1 (aux q hq).2
  have ew : centered ν p - centered ν q = w := by
    rw [← map_sub, ← eq, centered_mem]
  have h : ShiftBound K e w.val := by
    rw [← ew, Submodule.coe_sub, sub_eq_add_neg]
    exact g
  obtain ⟨a, _, v, hv, ev⟩ := h
  exact ⟨a, (show v = a • e - w from Subtype.ext ev) ▸ hv⟩

theorem bound_of_tests (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q)
    (bz : ∀ z ∈ S, z ≠ 0 → ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z))
    (add : ∀ {v w}, v ∈ K → w ∈ K → v + w ∈ K)
    (smul : ∀ {a : ℝ} {v}, 0 ≤ a → v ∈ K → a • v ∈ K)
    (proper : -e ∉ K)
    (up : ∃ C : ℝ, ∃ v ∈ K, v.val = (1 + C • u 1) - (u 2 + C • (1 : A)))
    (lo : ∃ C : ℝ, ∃ v ∈ K, v.val = (u (-1) + C • u 1) - (1 + C • (1 : A))) :
    OrderBase K e :=
  bound_base m sh us span bz add smul proper (bound_shifts sh up lo).1 (bound_shifts sh up lo).2

end AnchorRates

#print axioms AnchorRates.bound_center
#print axioms AnchorRates.bound_base
#print axioms AnchorRates.bound_of_tests
