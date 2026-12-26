import SpliceSample

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}

open Filter Topology
variable {n j : ℕ → ℕ} {x : ℝ}


def weight (f : ℝ → ℝ) (n i : ℕ) :=
  exp (-∑ r ∈ Finset.range i, f (parameter n r))

def ahead (f : ℝ → ℝ) (n i m : ℕ) :=
  exp (-∑ r ∈ Finset.range m, f (parameter n (i+r)))

def prior (f : ℝ → ℝ) (n i m : ℕ) :=
  exp (∑ r ∈ Finset.range m, f (parameter n (i-(r+1))))

theorem weight_pos (f : ℝ → ℝ) (n i : ℕ) : 0 < weight f n i := exp_pos _

theorem weight_next (f : ℝ → ℝ) (n i m : ℕ) :
    weight f n (i+m) / weight f n i = ahead f n i m := by
  rw [weight,weight,ahead,← exp_sub,Finset.sum_range_add]
  congr 1
  ring

theorem weight_prev (f : ℝ → ℝ) (n i m : ℕ) (h : m ≤ i) :
    weight f n (i-m) / weight f n i = prior f n i m := by
  rw [weight,weight,prior,← exp_sub]
  congr 1
  have a := Finset.sum_range_add (fun r => f (parameter n r)) (i-m) m
  rw [Nat.sub_add_cancel h] at a
  rw [a]
  have b : ∑ r ∈ Finset.range m, f (parameter n (i-(r+1))) =
      ∑ r ∈ Finset.range m, f (parameter n (i-m+r)) := by
    rw [← Finset.sum_range_reflect (fun r => f (parameter n (i-(r+1)))) m]
    exact Finset.sum_congr rfl fun r hr => by
      rw [Finset.mem_range] at hr
      congr 2
      omega
  rw [b]
  ring

theorem weight_twist (f : ℝ → ℝ) (a : ℝ) (n i : ℕ) :
    weight (fun t => f t-a) n i = weight f n i * exp (i*a) := by
  simp only [weight,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← exp_add]
  congr 1
  ring

theorem Sample.ahead_limit (s : Sample n j x) {f : ℝ → ℝ} (hf : Continuous f) (m : ℕ) :
    Tendsto (fun k => ahead f (n k) (j k) m) atTop (𝓝 (exp (-(m:ℝ) * f (position x)))) := by
  have d (r : ℕ) : Tendsto (fun k => f (parameter (n k) (j k+r))) atTop
      (𝓝 (f (position x))) := hf.continuousAt.tendsto.comp (s.plus r)
  simpa [ahead] using (tendsto_finsetSum (Finset.range m) (fun r _ => d r)).neg.rexp

theorem Sample.prior_limit (s : Sample n j x) {f : ℝ → ℝ} (hf : Continuous f) (m : ℕ) :
    Tendsto (fun k => prior f (n k) (j k) m) atTop (𝓝 (exp ((m:ℝ) * f (position x)))) := by
  have d (r : ℕ) : Tendsto (fun k => f (parameter (n k) (j k-(r+1)))) atTop
      (𝓝 (f (position x))) := hf.continuousAt.tendsto.comp (s.minus (r+1))
  simpa [prior] using (tendsto_finsetSum (Finset.range m) (fun r _ => d r)).rexp

theorem Sample.inside (s : Sample n j x) (m : ℕ) (p : x ≠ 0) (q : x ≠ 1) :
    ∀ᶠ k in atTop, m ≤ j k ∧ j k + m ≤ n k := by
  have h := lt_of_le_of_ne s.interval.1 (Ne.symm p)
  have l := lt_of_le_of_ne s.interval.2 q
  have z : Tendsto (fun k => (m : ℝ) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp s.large)
  filter_upwards [z.eventually_lt s.point h,((s.shift_ratio m).1).eventually
    (gt_mem_nhds l),s.large.eventually (eventually_gt_atTop 0)] with k a b c
  have t : (0:ℝ) < n k := by exact_mod_cast c
  have r := (div_lt_div_iff_of_pos_right t).mp a
  have u := (div_lt_one t).mp b
  exact ⟨by exact_mod_cast r.le,by exact_mod_cast u.le⟩

end FlagSplice
