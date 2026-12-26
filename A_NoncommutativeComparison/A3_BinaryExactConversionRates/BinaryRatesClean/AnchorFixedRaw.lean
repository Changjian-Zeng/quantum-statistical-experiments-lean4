import AnchorFixedPower

noncomputable section

open Filter

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {S : Set A}
  {e : ν.toLinearMap.ker} {u : ℝ → A} {x y z : A}

theorem anchor_powers_raw (b : OrderBase K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    {d t : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z))
    (h : ∃ v ∈ K, v.val = z * (u d * y - x)) (lt : d < t) :
    ∀ᶠ n : ℕ in atTop, ∃ v ∈ K, v.val = u ((n : ℝ) * t) * y ^ n - x ^ n := by
  obtain ⟨c, hc, hc'⟩ := hz
  obtain ⟨v, hv, ev⟩ := h
  refine anchor_powers b m sh us hx hy hc' ⟨_, b.smul hc.le hv, ?_⟩ lt
  change c • v.val = _
  rw [ev, smul_mul_assoc]

theorem anchor_feasible (b : OrderBase K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (hx : Brackets ν K u x) (hy : Brackets ν K u y) :
    ∃ t : ℝ, ∃ v ∈ K, v.val = u t * y - x := by
  obtain ⟨_, r, _, v, hv, ev⟩ := hx
  obtain ⟨l, _, ⟨w, hw, ew⟩, _⟩ := hy
  refine ⟨r - l, _, b.add hv (m.stable _ (us (r - l)) w hw), ?_⟩
  change v.val + u (r - l) * w.val = _
  rw [ev, ew, mul_sub, ← sh.add, sub_add_cancel]
  ring

theorem anchor_lift (m : MultCone ν S K) (sh : ScalarShift ν K e u)
    (us : ∀ t, u t ∈ S) (hy : y ∈ S) {s t : ℝ} (le : s ≤ t) :
    ∃ v ∈ K, v.val = u t * y - u s * y := by
  obtain ⟨v, hv, ev⟩ := anchor_shift_mono m sh us le
  refine ⟨_, m.stable y hy v hv, ?_⟩
  rw [act_val, ev, mul_comm, sub_mul]

end AnchorRates

#print axioms AnchorRates.anchor_powers_raw
#print axioms AnchorRates.anchor_feasible
#print axioms AnchorRates.anchor_lift

