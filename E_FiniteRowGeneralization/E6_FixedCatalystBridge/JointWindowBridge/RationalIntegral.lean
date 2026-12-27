import PoissonWindow
noncomputable section
namespace LieMemory
open Real MeasureTheory
variable {α β : Type} [Fintype α] [Fintype β]

def mixture (p q t : ℝ) := t*p + (1-t)*q
def fraction (p q t : ℝ) := p^2 / mixture p q t
def logSlope (p q t : ℝ) := p * (p-q) / mixture p q t

theorem mixture_pos {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < mixture p q t := by
  rcases ht.1.eq_or_lt with e|a
  · subst t
    simpa [mixture] using hq
  exact add_pos_of_pos_of_nonneg (mul_pos a hp)
    (mul_nonneg (sub_nonneg.mpr ht.2) hq.le)

theorem slope_cont {p q : ℝ} (hp : 0 ≤ p) (dom : 0 < p → 0 < q) :
    ContinuousOn (logSlope p q) (Set.Icc (0 : ℝ) 1) := by
  rcases hp.eq_or_lt with e|a
  · subst p
    rw [show logSlope 0 q = fun _ => 0 by funext t; simp [logSlope]]
    exact continuousOn_const
  exact continuousOn_const.div
    (show Continuous (mixture p q) by unfold mixture; fun_prop).continuousOn
    fun _ ht => (mixture_pos a (dom a) ht).ne'

theorem slope_integral {p q : ℝ} (hp : 0 ≤ p) (dom : 0 < p → 0 < q) :
    (∫ t in (0:ℝ)..1, logSlope p q t) = p * log (p/q) := by
  rcases hp.eq_or_lt with e|a
  · subst p
    simp [logSlope]
  have hq := dom a
  have b (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => p * log (mixture p q t)) (logSlope p q t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hm : HasDerivAt (mixture p q) (p-q) t := by
      simpa [mixture] using!
        (((hasDerivAt_id' t).mul_const p).add (((hasDerivAt_id' t).const_sub 1).mul_const q))
    simpa only [logSlope,mul_div_assoc] using (hm.log (mixture_pos a hq ht).ne').const_mul p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt b
    ((slope_cont hp dom).intervalIntegrable_of_Icc zero_le_one)]
  simp [mixture,log_div a.ne' hq.ne',mul_sub]

theorem fraction_eq {p q t : ℝ} (hp : 0 ≤ p) (dom : 0 < p → 0 < q)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    fraction p q t = (1-t) * logSlope p q t + p := by
  rcases hp.eq_or_lt with e|a
  · subst p; simp [fraction,logSlope]
  have h := (mixture_pos a (dom a) ht).ne'
  unfold fraction logSlope
  field_simp
  unfold mixture
  ring

def meanSlope (w P Q : α → ℝ) (t : ℝ) := ∑ i, w i * logSlope (P i) (Q i) t

def meanFraction (w P Q : α → ℝ) (t : ℝ) := ∑ i, w i * fraction (P i) (Q i) t

theorem meanSlope_cont (w : α → ℝ) {P Q : α → ℝ}
    (hp : ∀ i, 0 ≤ P i) (dom : ∀ i, 0 < P i → 0 < Q i) :
    ContinuousOn (meanSlope w P Q) (Set.Icc (0:ℝ) 1) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (slope_cont (hp i) (dom i))

theorem meanSlope_integral (w : α → ℝ) {P Q : α → ℝ}
    (hp : ∀ i, 0 ≤ P i) (dom : ∀ i, 0 < P i → 0 < Q i) :
    (∫ t in (0:ℝ)..1, meanSlope w P Q t) = ∑ i, w i * (P i * log (P i/Q i)) := by
  unfold meanSlope
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => w i * logSlope (P i) (Q i) t) (fun i _ =>
    ((continuousOn_const (c := w i)).mul (slope_cont (hp i) (dom i))).intervalIntegrable_of_Icc zero_le_one)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,slope_integral (hp i) (dom i)]

theorem meanFraction_eq (w : α → ℝ) {P Q : α → ℝ}
    (hp : ∀ i, 0 ≤ P i) (dom : ∀ i, 0 < P i → 0 < Q i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    meanFraction w P Q t = (1-t) * meanSlope w P Q t + ∑ i, w i * P i := by
  unfold meanFraction meanSlope
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fraction_eq (hp i) (dom i) ht]
  ring

theorem compare_measured {P Q : α → ℝ} {w a b : β → ℝ}
    (hp : ∀ i, 0 ≤ P i) (dom : ∀ i, 0 < P i → 0 < Q i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (mass : ∑ i, P i = ∑ j, w j * a j)
    (cmp : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∑ i, fraction (P i) (Q i) t ≤ meanFraction w a b t) :
    discrepancy P Q ≤ ∑ i, w i * (a i * log (a i / b i)) := by
  let v : α → ℝ := fun _ => 1
  have supp : ∀ i, 0 < a i → 0 < b i := fun i _ => hb i
  have eq : discrepancy P Q = ∫ t in (0:ℝ)..1, meanSlope v P Q t := by
    simp [meanSlope_integral v hp dom,discrepancy,v]
  rw [eq,← meanSlope_integral w ha supp]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((meanSlope_cont v hp dom).intervalIntegrable_of_Icc zero_le_one)
    ((meanSlope_cont w ha supp).intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  have h : meanFraction v P Q t ≤ meanFraction w a b t := by
    simpa [meanFraction,v] using cmp t ht
  rw [meanFraction_eq v hp dom (Set.Ioo_subset_Icc_self ht),
    meanFraction_eq w ha supp (Set.Ioo_subset_Icc_self ht)] at h
  simp only [show ∑ i, v i * P i = ∑ i, P i by simp [v],mass,add_le_add_iff_right] at h
  exact (mul_le_mul_iff_of_pos_left (sub_pos.mpr ht.2)).mp h

end LieMemory
