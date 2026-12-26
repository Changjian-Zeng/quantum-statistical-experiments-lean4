import AnchorFixedRaw

noncomputable section
namespace AnchorRates
open Set Filter Topology
set_option maxHeartbeats 1200000

theorem costs_tendsto (C : ℕ → Set ℝ) (R : ℝ)
    (ne : ∀ n, 0 < n → (C n).Nonempty)
    (lower : ∀ n, 0 < n → ∀ t ∈ C n, (n:ℝ) * R ≤ t)
    (upper : ∀ r : ℝ, R < r → ∀ᶠ n : ℕ in atTop, (n:ℝ) * r ∈ C n) :
    Tendsto (fun n : ℕ => sInf (C n) / (n:ℝ)) atTop (𝓝 R) ∧
      IsGLB (Set.range (fun n : ℕ => sInf (C (n+1)) / ((n:ℝ)+1))) R := by
  have lo (n : ℕ) (hn : 0 < n) : R ≤ sInf (C n) / (n:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
    exact le_csInf (ne n hn) (lower n hn)
  have hi (r : ℝ) (hr : R < r) :
      ∀ᶠ n : ℕ in atTop, sInf (C n) / (n:ℝ) < r := by
    obtain ⟨d,p,q⟩ := exists_between hr
    filter_upwards [eventually_gt_atTop 0, upper d p] with n hn h
    refine lt_of_le_of_lt ?_ q
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm d]
    exact csInf_le ⟨_,lower n hn⟩ h
  constructor
  · apply tendsto_order.mpr
    refine ⟨?_,hi⟩
    intro r hr
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hr.trans_le (lo n hn)
  · constructor
    · rintro _ ⟨n,rfl⟩
      simpa only [Nat.cast_succ] using lo (n+1) (Nat.succ_pos n)
    · intro r hr
      by_contra! lt
      obtain ⟨n,hn,p⟩ := ((eventually_gt_atTop 0).and (hi r lt)).exists
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.cast_succ] at p
      exact p.not_ge (hr ⟨n,rfl⟩)

theorem costs_attain (C : ℕ → Set ℝ) (R : ℝ)
    (ne : ∀ n, 0 < n → (C n).Nonempty)
    (lower : ∀ n, 0 < n → ∀ t ∈ C n, (n:ℝ) * R ≤ t)
    (closed : ∀ n, 0 < n → IsClosed (C n)) (n : ℕ) (hn : 0 < n) :
    sInf (C n) ∈ C n := by
  have b : BddBelow (C n) := ⟨_,lower n hn⟩
  apply (closed n hn).csInf_mem <;> first | exact ne n hn | exact b

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e : ν.toLinearMap.ker} {u : ℝ → A} {x y : A}

theorem power_feasible (b : OrderBase K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (bx : Brackets ν K u x) (by' : Brackets ν K u y)
    (n : ℕ) : ∃ t : ℝ, ∃ v ∈ K, v.val = u t * y^n - x^n := by
  obtain ⟨t,v,hv,f⟩ := anchor_feasible b m sh us bx by'
  obtain ⟨w,hw,h⟩ := anchor_repeat b m hx (m.mul (us t) hy) (z:=1)
    ⟨v,hv,by rw [one_mul,f]⟩ n
  rw [one_mul,mul_pow,← anchor_power_shift sh] at h
  exact ⟨_,w,hw,h⟩

end AnchorRates
#print axioms AnchorRates.costs_tendsto
#print axioms AnchorRates.costs_attain
#print axioms AnchorRates.power_feasible