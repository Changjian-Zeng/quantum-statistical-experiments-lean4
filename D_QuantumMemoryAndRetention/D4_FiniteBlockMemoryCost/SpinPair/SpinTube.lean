import SpinScaling
import SpinRecurrence

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 700000

/-- The leading root has a fixed positive lower bound a, a Lipschitz
constant L and a relative gap ε. -/
def tubeConstant (a L ε : ℝ) := 2*(L + 2/a)/ε

theorem tube_constant_pos {a L ε : ℝ} (ha : 0 < a) (hl : 0 ≤ L) (he : 0 < ε) :
    0 < tubeConstant a L ε := by
  unfold tubeConstant
  positivity

theorem tube_balance {a L ε : ℝ} (hl : 0 ≤ L) (he : 0 < ε) :
    (1-ε/2)*(tubeConstant a L ε + L) + 2/a ≤ tubeConstant a L ε := by
  have e : ε * tubeConstant a L ε = 2*(L + 2/a) := by
    unfold tubeConstant
    exact mul_div_cancel₀ _ he.ne'
  linarith only [e,mul_nonneg he.le hl]

theorem tube_step {a L ε x z g q b δ : ℝ}
    (ha : 0 < a) (hl : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 ≤ δ)
    (sm : (tubeConstant a L ε + L)*δ ≤ ε/2*a)
    (hz : a ≤ z) (hq : 0 ≤ q) (gap : q ≤ (1-ε)*z^2)
    (hb : |b| ≤ δ) (root : z = g - q/z)
    (near : |x-z| ≤ (tubeConstant a L ε + L)*δ) :
    |g - (q+b)/x - z| ≤ tubeConstant a L ε * δ := by
  have zp := ha.trans_le hz
  have left := (abs_le.mp (near.trans sm)).1
  have xa : a/2 ≤ x := by nlinarith only [left,hz,mul_le_mul_of_nonneg_right he' ha.le]
  have xp : 0 < x := by linarith only [xa,ha]
  have rel : (1-ε/2)*z ≤ x := by
    linarith only [left,mul_le_mul_of_nonneg_left hz he.le]
  have fac : 0 ≤ 1-ε/2 := by linarith
  have coef : q/(z*x) ≤ 1-ε/2 := by
    rw [div_le_iff₀ (mul_pos zp xp)]
    calc
      _ ≤ (1-ε)*z^2 := gap
      _ ≤ (1-ε/2)*(z*((1-ε/2)*z)) := by nlinarith only [sq_nonneg (ε*z)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rel zp.le) fac
  have err : |b/x| ≤ 2/a*δ := by
    rw [abs_div,abs_of_pos xp]
    apply (div_le_iff₀ xp).mpr
    refine hb.trans ?_
    calc
      δ = 2/a*δ*(a/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left xa (by positivity)
  have ident : g - (q+b)/x - z = q/(z*x)*(x-z) - b/x := by
    have eg : g = z+q/z := by linarith only [root]
    rw [eg]
    field_simp
    ring
  rw [ident]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg hq (mul_pos zp xp).le)]
  refine (add_le_add (mul_le_mul coef near (abs_nonneg _) fac) err).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (tube_balance hl he) hd

theorem tube_log {a x z : ℝ} (ha : 0 < a) (hx : a/2 ≤ x) (hz : a/2 ≤ z) :
    |log x - log z| ≤ 2/a * |x-z| := by
  have xp : 0 < x := by linarith
  have zp : 0 < z := by linarith
  have side (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : a/2 ≤ v) :
      log u - log v ≤ 2/a * |u-v| := by
    rw [← log_div hu.ne' hv.ne']
    refine (log_le_sub_one_of_pos (div_pos hu hv)).trans ?_
    rw [show u/v - 1 = (u-v)/v by rw [sub_div,div_self hv.ne']]
    refine (div_le_iff₀ hv).mpr ((le_abs_self _).trans ?_)
    calc
      _ = 2/a * |u-v| * (a/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  exact abs_sub_le_iff.mpr ⟨side _ _ xp zp hz,by rw [abs_sub_comm x z]; exact side _ _ zp xp hx⟩

/-- Here r i denotes the ratio with numerator of degree i+1. The recurrence
only needs to hold along the part already known to have nonzero ratios. -/
theorem tube_estimate {h N : ℕ} {a L ε : ℝ} {r : ℕ → ℝ} {R g : ℝ → ℝ}
    (hh : 0 < h) (hn : N ≤ h) (ha : 0 < a) (hl : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (sm : (tubeConstant a L ε + L) * (1/(h:ℝ)) ≤ ε/2*a)
    (floorR : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), a ≤ R t)
    (lip : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), ∀ u ∈ Set.Icc (0:ℝ) ((N:ℝ)/h),
      |R t - R u| ≤ L * |t-u|)
    (gap : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), t*(1-t) ≤ (1-ε)*(R t)^2)
    (root : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), R t = g t - t*(1-t)/R t)
    (init : r 0 = g 0)
    (step : ∀ i : ℕ, i < N → r i ≠ 0 →
      r (i+1) = g (((i+1:ℕ):ℝ)/h) -
        (((i+1:ℕ):ℝ)/h)*(1-((i+1:ℕ):ℝ)/h+1/(h:ℝ))/r i) :
    ∀ i : ℕ, i ≤ N → 0 < r i ∧ a/2 ≤ r i ∧
      |r i - R ((i:ℝ)/h)| ≤ tubeConstant a L ε / h ∧
      |log (r i) - log (R ((i:ℝ)/h))| ≤ (2/a * tubeConstant a L ε) / h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have cp := tube_constant_pos ha hl he
  have dp : 0 < 1/(h:ℝ) := by positivity
  have member (i : ℕ) (hi : i ≤ N) : (i:ℝ)/h ∈ Set.Icc (0:ℝ) ((N:ℝ)/h) :=
    ⟨by positivity,div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hp.le⟩
  have lower (i : ℕ) (hi : i ≤ N)
      (bound : |r i - R ((i:ℝ)/h)| ≤ tubeConstant a L ε * (1/(h:ℝ))) : a/2 ≤ r i := by
    have h0 := floorR _ (member i hi)
    have h1 := (abs_le.mp bound).1
    linarith only [h0,h1,sm,mul_nonneg hl dp.le,mul_le_mul_of_nonneg_right he' ha.le]
  have bound : ∀ i : ℕ, i ≤ N →
      |r i - R ((i:ℝ)/h)| ≤ tubeConstant a L ε * (1/(h:ℝ)) := by
    intro i hi
    induction i with
    | zero =>
      have e := root 0 ⟨le_rfl,by positivity⟩
      simp only [zero_mul,zero_div,sub_zero] at e
      rw [init,Nat.cast_zero,zero_div,e,sub_self,abs_zero]
      exact (mul_pos cp dp).le
    | succ i ih =>
      have less : i ≤ N := Nat.le_of_succ_le hi
      have before := ih less
      have ri := lower i less before
      have rn : r i ≠ 0 := by linarith
      let t := ((i+1:ℕ):ℝ)/h
      have ht : t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h) := member (i+1) hi
      have t1 : t ≤ 1 := ht.2.trans ((div_le_one hp).mpr (Nat.cast_le.mpr hn))
      have move : |R ((i:ℝ)/h) - R t| ≤ L * (1/(h:ℝ)) := by
        have e := lip _ (member i less) t ht
        have d : (i:ℝ)/h-t = -(1/(h:ℝ)) := by
          unfold t
          push_cast
          ring
        rwa [d,abs_neg,abs_of_pos dp] at e
      have near : |r i - R t| ≤ (tubeConstant a L ε + L)*(1/(h:ℝ)) := by
        rw [add_mul]
        exact (abs_sub_le _ _ _).trans (add_le_add before move)
      have hb : |t*(1/(h:ℝ))| ≤ 1/(h:ℝ) := by
        rw [abs_of_nonneg (mul_nonneg ht.1 dp.le)]
        exact mul_le_of_le_one_left dp.le t1
      rw [step i hi rn]
      change |g t - t*(1-t+1/(h:ℝ))/r i - R t| ≤ _
      rw [mul_add]
      exact tube_step ha hl he he' dp.le sm (floorR t ht)
        (mul_nonneg ht.1 (sub_nonneg.mpr t1)) (gap t ht) hb (root t ht) near
  intro i hi
  have b := bound i hi
  have lo := lower i hi b
  have z := floorR _ (member i hi)
  have q := (tube_log ha lo (show a/2 ≤ R ((i:ℝ)/h) by linarith)).trans
    (mul_le_mul_of_nonneg_left b (by positivity))
  rw [← mul_assoc, mul_one_div] at q
  rw [mul_one_div] at b
  exact ⟨by linarith,lo,b,q⟩

theorem wave_tube {c s : ℝ} {h j N : ℕ} {a L ε : ℝ} {R : ℝ → ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1) (hj : j ≤ h)
    (hh : 0 < h) (hn : N ≤ h) (ha : 0 < a) (hl : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (sm : (tubeConstant a L ε + L) * (1/(h:ℝ)) ≤ ε/2*a)
    (floorR : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), a ≤ R t)
    (lip : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), ∀ u ∈ Set.Icc (0:ℝ) ((N:ℝ)/h),
      |R t - R u| ≤ L * |t-u|)
    (gap : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), t*(1-t) ≤ (1-ε)*(R t)^2)
    (root : ∀ t ∈ Set.Icc (0:ℝ) ((N:ℝ)/h), R t = waveDrift c s t ((j:ℝ)/h) - t*(1-t)/R t) :
    ∀ i : ℕ, i ≤ N → 0 < stepRatio c s h j i ∧ a/2 ≤ stepRatio c s h j i ∧
      |stepRatio c s h j i - R ((i:ℝ)/h)| ≤ tubeConstant a L ε / h ∧
      |log (stepRatio c s h j i) - log (R ((i:ℝ)/h))| ≤ (2/a * tubeConstant a L ε) / h := by
  exact tube_estimate (g := fun t => waveDrift c s t ((j:ℝ)/h))
    hh hn ha hl he he' sm floorR lip gap root (step_first hc hs hu hh hj)
    (fun _ _ hr => step_next hc hs hu hh hj hr)

theorem tube_log_sum {h N : ℕ} {r : ℕ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hh : 0 < h) (hn : N ≤ h) (hb : 0 ≤ B)
    (err : ∀ i : ℕ, i < N → |log (r i) - log (R ((i:ℝ)/h))| ≤ B/h) :
    |(∑ i ∈ Finset.range N, log (r i)) - ∑ i ∈ Finset.range N, log (R ((i:ℝ)/h))| ≤ B := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i hi => err i (Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity : 0 ≤ B/h)).trans_eq
    (mul_div_cancel₀ B (by positivity))

end SpinLattice

#print axioms SpinLattice.wave_tube
#print axioms SpinLattice.tube_log_sum

#print axioms SpinLattice.tubeConstant
#print axioms SpinLattice.tube_constant_pos
#print axioms SpinLattice.tube_balance
#print axioms SpinLattice.tube_step
#print axioms SpinLattice.tube_log
#print axioms SpinLattice.tube_estimate
