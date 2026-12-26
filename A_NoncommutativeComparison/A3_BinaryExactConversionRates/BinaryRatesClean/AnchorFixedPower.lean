import AnchorEnlarge
import AnchorCharacterLine

noncomputable section

open Filter

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {S : Set A}
  {e : ν.toLinearMap.ker} {u : ℝ → A} {x y z : A}

theorem anchor_power_mem (m : MultCone ν S K) (hx : x ∈ S) (n : ℕ) : x ^ n ∈ S := by
  induction n with
  | zero => rw [pow_zero]; exact m.one
  | succ n ih => rw [pow_succ]; exact m.mul ih hx

theorem anchor_power_shift (sh : ScalarShift ν K e u) (d : ℝ) (n : ℕ) :
    u ((n : ℝ) * d) = (u d) ^ n := by
  induction n with
  | zero => simp [sh.zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sh.add, ih, pow_succ]

theorem anchor_shift_mono (m : MultCone ν S K) (sh : ScalarShift ν K e u)
    (us : ∀ t, u t ∈ S) {a b : ℝ} (ab : a ≤ b) : ∃ v ∈ K, v.val = u b - u a := by
  obtain ⟨v, hv, he⟩ := sh.nonneg (b - a) (sub_nonneg.mpr ab)
  refine ⟨_, m.stable (u a) (us a) v hv, ?_⟩
  rw [act_val, he, mul_sub, mul_one, ← sh.add, show a + (b - a) = b by ring]

theorem anchor_repeat (b : OrderBase K e) (m : MultCone ν S K)
    (hx : x ∈ S) (hy : y ∈ S) (h : ∃ v ∈ K, v.val = z * (y - x)) (n : ℕ) :
    ∃ v ∈ K, v.val = z * (y ^ n - x ^ n) := by
  obtain ⟨v, hv, he⟩ := h
  induction n with
  | zero => exact ⟨0, b.zero, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, ew⟩ := ih
    refine ⟨_, b.add (m.stable y hy w hw) (m.stable _ (anchor_power_mem m hx n) v hv), ?_⟩
    change y * w.val + x ^ n * v.val = _
    rw [he, ew, pow_succ, pow_succ]
    ring

theorem anchor_finish (b : OrderBase K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    {d l r : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (lo : ∃ v ∈ K, v.val = z - u l) (hi : ∃ v ∈ K, v.val = u r - z)
    (h : ∃ v ∈ K, v.val = z * (u d * y - x)) (n : ℕ) :
    ∃ v ∈ K, v.val = u ((n : ℝ) * d + r - l) * y ^ n - x ^ n := by
  obtain ⟨v, hv, ev⟩ := lo
  obtain ⟨w, hw, ew⟩ := hi
  have hy' := m.mul (us d) hy
  obtain ⟨p, hp, ep⟩ := anchor_repeat b m hx hy' h n
  have h1 := m.stable _ (anchor_power_mem m hx n) v hv
  have h2 := m.stable _ (anchor_power_mem m hy' n) w hw
  refine ⟨_, m.stable _ (us (-l)) _ (b.add (b.add h1 hp) h2), ?_⟩
  change u (-l) * (x ^ n * v.val + p.val + (u d * y) ^ n * w.val) = _
  have inv : u (-l) * u l = 1 := by rw [← sh.add, neg_add_cancel, sh.zero]
  rw [ev, ew, ep, sub_eq_add_neg ((n : ℝ) * d + r) l, sh.add, sh.add, anchor_power_shift sh, mul_pow]
  linear_combination -x ^ n * inv

theorem anchor_powers (b : OrderBase K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    {d t : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : Brackets ν K u z)
    (h : ∃ v ∈ K, v.val = z * (u d * y - x)) (lt : d < t) :
    ∀ᶠ n : ℕ in atTop, ∃ v ∈ K, v.val = u ((n : ℝ) * t) * y ^ n - x ^ n := by
  obtain ⟨l, r, lo, hi⟩ := hz
  obtain ⟨N, hn⟩ := exists_nat_gt ((r - l) / (t - d))
  filter_upwards [eventually_ge_atTop N] with n gn
  have up : (n : ℝ) * d + r - l ≤ n * t := by
    have g : (N : ℝ) ≤ n := by exact_mod_cast gn
    have hl := (div_lt_iff₀ (sub_pos.mpr lt)).mp (hn.trans_le g)
    linarith
  obtain ⟨v, hv, ev⟩ := anchor_finish b m sh us hx hy lo hi h n
  obtain ⟨w, hw, ew⟩ := anchor_shift_mono m sh us up
  refine ⟨_, b.add hv (m.stable _ (anchor_power_mem m hy n) w hw), ?_⟩
  change v.val + y ^ n * w.val = _
  rw [ev, ew]
  ring

end AnchorRates

#print axioms AnchorRates.anchor_power_mem
#print axioms AnchorRates.anchor_power_shift
#print axioms AnchorRates.anchor_shift_mono
#print axioms AnchorRates.anchor_repeat
#print axioms AnchorRates.anchor_finish
#print axioms AnchorRates.anchor_powers

