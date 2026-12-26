import AnchorFixedRaw

noncomputable section

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {S : Set A}
  {e : ν.toLinearMap.ker} {u : ℝ → A} {x y : A}

theorem anchor_geometric (m : MultCone ν S K)
    (hx : x ∈ S) (hy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1) (n : ℕ) :
    ∃ z ∈ S, ν z = n ∧ z * (y - x) = y ^ n - x ^ n := by
  induction n with
  | zero => exact ⟨0, m.zero, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, nz, ev⟩ := ih
    refine ⟨_, m.add (m.mul hy hz) (anchor_power_mem m hx n), ?_, ?_⟩
    · rw [map_add, map_mul, map_pow, nx, ny, one_pow, one_mul, nz, Nat.cast_succ]
    · rw [add_mul, mul_assoc, ev, pow_succ, pow_succ]
      ring

theorem anchor_cycle (b : OrderBase K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1)
    {n : ℕ} (hn : 0 < n) {T : ℝ} (h : ∃ v ∈ K, v.val = u T * y ^ n - x ^ n) :
    ∃ z ∈ S, ν z = 1 ∧ ∃ v ∈ K, v.val = z * (u (T / n) * y - x) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have unit : ν (u (T / n) * y) = 1 := by rw [map_mul, sh.anchor, ny, one_mul]
  obtain ⟨z, hz, nz, ev⟩ := anchor_geometric m hx (m.mul (us _) hy) nx unit n
  obtain ⟨v, hv, hv'⟩ := h
  have pos := inv_nonneg.mpr pn.le
  refine ⟨_, m.smul pos hz, ?_, _, b.smul pos hv, ?_⟩
  · rw [map_smul, nz, smul_eq_mul, inv_mul_cancel₀ pn.ne']
  · change (n : ℝ)⁻¹ • v.val = _
    rw [hv', smul_mul_assoc, ev, mul_pow, ← anchor_power_shift sh, mul_div_cancel₀ _ pn.ne']

end AnchorRates

#print axioms AnchorRates.anchor_geometric
#print axioms AnchorRates.anchor_cycle

