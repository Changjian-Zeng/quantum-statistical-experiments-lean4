import AnchorFixedPower

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {S : Set A}
  {e : ν.toLinearMap.ker} {u : ℝ → A} {x y z : A}

structure OrderSeed (K : Set ν.toLinearMap.ker) (e : ν.toLinearMap.ker) : Prop where
  add : ∀ {v w}, v ∈ K → w ∈ K → v + w ∈ K
  smul : ∀ {a : ℝ} {v}, 0 ≤ a → v ∈ K → a • v ∈ K
  unit : e ∈ K

def ShiftBound (K : Set ν.toLinearMap.ker) (e : ν.toLinearMap.ker) (x : A) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∃ v ∈ K, v.val = a • e.val - x

theorem seed_zero (b : OrderSeed K e) : (0 : ν.toLinearMap.ker) ∈ K := by
  simpa only [zero_smul] using b.smul (le_refl (0 : ℝ)) b.unit

theorem bound_zero (b : OrderSeed K e) : ShiftBound K e 0 := by
  exact ⟨0, le_rfl, 0, seed_zero b, by simp⟩

theorem bound_unit (b : OrderSeed K e) : ShiftBound K e e.val := by
  exact ⟨1, zero_le_one, 0, seed_zero b, by simp⟩

theorem bound_add (b : OrderSeed K e) (hx : ShiftBound K e x) (hy : ShiftBound K e y) :
    ShiftBound K e (x + y) := by
  obtain ⟨a, ha, v, hv, ev⟩ := hx
  obtain ⟨d, hd, w, hw, ew⟩ := hy
  refine ⟨a + d, add_nonneg ha hd, _, b.add hv hw, ?_⟩
  change v.val + w.val = _
  rw [ev, ew, add_smul]
  abel

theorem bound_smul (b : OrderSeed K e) (hx : ShiftBound K e x) {t : ℝ} (ht : 0 ≤ t) :
    ShiftBound K e (t • x) := by
  obtain ⟨a, ha, v, hv, ev⟩ := hx
  refine ⟨t * a, mul_nonneg ht ha, _, b.smul ht hv, ?_⟩
  change t • v.val = _
  rw [ev, smul_sub, smul_smul]

theorem bound_trans (b : OrderSeed K e) (hy : ShiftBound K e y)
    (h : ∃ v ∈ K, v.val = y - x) : ShiftBound K e x := by
  obtain ⟨a, ha, v, hv, ev⟩ := hy
  obtain ⟨w, hw, ew⟩ := h
  refine ⟨a, ha, _, b.add hv hw, ?_⟩
  change v.val + w.val = _
  rw [ev, ew]
  abel

theorem bound_act (b : OrderSeed K e) (m : MultCone ν S K) (hz : z ∈ S)
    (h : ∃ a : ℝ, a • e - act ν z e ∈ K)
    (hx : ShiftBound K e x) : ShiftBound K e (z * x) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc, v, hv, ev⟩ := hx
  let d := max a 0
  have hd : 0 ≤ d := le_max_right _ _
  have hw : d • e - act ν z e ∈ K := by
    have g := b.add (b.smul (sub_nonneg.mpr (le_max_left a 0)) b.unit) ha
    rwa [← add_sub_assoc, ← add_smul, sub_add_cancel] at g
  refine ⟨c * d, mul_nonneg hc hd, _, b.add (b.smul hc hw) (m.stable z hz v hv), ?_⟩
  change c • (d • e.val - z * e.val) + z * v.val = _
  rw [ev, smul_sub, smul_smul, mul_sub, mul_smul_comm]
  abel

end AnchorRates

#print axioms AnchorRates.OrderSeed
#print axioms AnchorRates.ShiftBound
#print axioms AnchorRates.seed_zero
#print axioms AnchorRates.bound_zero
#print axioms AnchorRates.bound_unit
#print axioms AnchorRates.bound_add
#print axioms AnchorRates.bound_smul
#print axioms AnchorRates.bound_trans
#print axioms AnchorRates.bound_act
