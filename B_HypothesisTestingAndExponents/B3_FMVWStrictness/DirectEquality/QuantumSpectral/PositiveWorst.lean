import QuantumSpectral.PositiveRate
import QuantumSpectral.PositiveLengths
import QuantumSpectral.StrongWorst

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology
variable {a : ℝ}

theorem rate_strict (hs : StateFamily S) (ht : PositiveFamily T) :
    strongRate S T r < a ↔ ∃ n : ℕ, 0 < n ∧ ∃ p : ℝ, Real.exp (-(n:ℝ)*a) < p ∧
      StrongFeasible S T n r p := by
  constructor
  · intro h
    obtain ⟨n,hn,lt⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((rate_tendsto hs ht r).eventually (gt_mem_nhds h))).exists
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    refine ⟨n,hn,_,?_,best_realized hs ht n r⟩
    apply (Real.lt_log_iff_exp_lt (best_bounds hs ht n r).1).mp
    have t := (div_lt_iff₀ hp).mp lt
    linarith
  · rintro ⟨n,hn,p,hp,hf⟩
    apply lt_of_le_of_lt (rate_block hs ht hn r)
    have t := (Real.lt_log_iff_exp_lt (best_bounds hs ht n r).1).mpr
      (hp.trans_le (hf.le_best hs))
    apply (div_lt_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)).mpr
    linarith

theorem rate_uniform_bound (hs : StateFamily S) (ht : PositiveFamily T)
    {c : ℝ} (hc : 0 < c)
    (hh : ∀ n : ℕ, StrongFeasible S T n r (c * Real.exp (-(n:ℝ)*a))) :
    strongRate S T r ≤ a := by
  have lim := (tendsto_const_nhds (x := a)).sub
    (tendsto_const_nhds (x := Real.log c) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at lim
  apply le_of_tendsto_of_tendsto (rate_tendsto hs ht r) lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have t := Real.log_le_log (mul_pos hc (Real.exp_pos _)) ((hh n).le_best hs)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at t
  change -Real.log (bestSuccess S T n r) / n ≤ a - Real.log c / (n:ℝ)
  rw [div_le_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem single_upper_semicontinuous (hs : StateFamily S) (ht : PositiveFamily T) (r : ℝ) :
    UpperSemicontinuousOn (fun Z => strongRate {Z} T r) S := by
  intro Z hz a ha
  obtain ⟨n,hn,p,hp,f,hf,lo,hi⟩ := (rate_strict (hs.single hz) ht).mp ha
  have hc : ContinuousOn f S := continuousOn_iff_continuous_domRestrict.mpr
    (hf.trial.continuous continuous_subtype_val (fun x => (hs.2 x.val x.property).1))
  have h : Real.exp (-(n:ℝ)*a) < f Z := hp.trans_le (lo _ (mem_singleton _))
  filter_upwards [(hc Z hz).eventually (lt_mem_nhds h),self_mem_nhdsWithin] with Y hy hY
  apply (rate_strict (hs.single hY) ht).mpr
  exact ⟨n,hn,f Y,hy,f,hf,by simp,hi⟩

theorem hardest_single (hs : StateFamily S) (ht : PositiveFamily T) (hc : IsCompact S) (r : ℝ) :
    ∃ Z ∈ S, strongRate S T r = strongRate {Z} T r := by
  obtain ⟨Z,hz,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hs.1 hc
    (single_upper_semicontinuous hs ht r)
  refine ⟨Z,hz,le_antisymm ?_ (rate_mono hs ht (hs.single hz) ht
    (fun n => best_restrict hs ht (hs.single hz) (singleton_subset_iff.mpr hz)
      (Subset.refl T) n le_rfl))⟩
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨c,hc',hh⟩ := strong_all_lengths (r := r) (a := a) hs ht hc
    (fun Y hy => (rate_strict (hs.single hy) ht).mp (lt_of_le_of_lt (hm hy) ha))
  exact ha'.not_ge (rate_uniform_bound hs ht hc' hh)

end QuantumSpectral.Positive
