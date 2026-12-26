import QuantumSpectral.MetricGapStrict

/-! A strict asymptotic margin is equivalent to using a single larger threshold.
Blockwise strictness alone has a different endpoint. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S T : Set (Space m)} {r e t : ℝ}

theorem strict_sub_witness (hs : StateFamily S) (ht : StateFamily T)
    (he : e ∈ strictSubCosts S T r) : ∃ t > r, strongRate S T t ≤ e := by
  obtain ⟨F,⟨read,u,hu,h⟩,low⟩ := he
  obtain ⟨v,hv,hvu⟩ := exists_between hu
  exact ⟨v,hv,strict_sub_cost_lower hs ht ⟨F,⟨read,u,hvu,h⟩,low⟩⟩

theorem strict_from_larger (hs : StateFamily S) (ht : StateFamily T)
    (hr : r < t) (he : strongRate S T t ≤ e) : e ∈ strictCosts S T r := by
  have pick (n : ℕ) : ∃ f, Readout m n f ∧
      (∀ X ∈ S, bestSuccess S T n t ≤ f X) ∧
      (∀ Y ∈ T, f Y ≤ Real.exp (-(n:ℝ)*t)) := best_realized hs ht n t
  choose F read lo hi using pick
  refine ⟨F,⟨read,t,hr,Eventually.of_forall hi⟩,?_⟩
  intro a ha
  filter_upwards [(rate_tendsto hs ht t).eventually (gt_mem_nhds (he.trans_lt ha)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  have np : 0 < (n:ℝ) := by exact_mod_cast hn'
  have u := (div_lt_iff₀ np).mp hn
  intro X hx
  apply le_trans _ (lo n X hx)
  apply (Real.le_log_iff_exp_le (best_bounds hs ht n t).1).mp
  linarith

theorem strict_costs_exact (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    strictCosts S T r = strictSubCosts S T r ∧
    strictCosts S T r = {e | ∃ t > r, strongRate S T t ≤ e} := by
  have f : strictSubCosts S T r ⊆ {e | ∃ t > r, strongRate S T t ≤ e} :=
    fun _ h => strict_sub_witness hs ht h
  have g : {e | ∃ t > r, strongRate S T t ≤ e} ⊆ strictCosts S T r := by
    rintro _ ⟨u,hu,h⟩
    exact strict_from_larger hs ht hu h
  have a := strictCosts_subset S T r
  exact ⟨Subset.antisymm a (f.trans g),Subset.antisymm (a.trans f) g⟩

theorem strict_attained_iff (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    IsLeast (strictCosts S T r) (strongRate S T r) ↔
      ∃ t > r, ∀ u ∈ Icc r t, strongRate S T u = strongRate S T r := by
  have lo := (strict_infimum hs ht r).1.1
  constructor
  · intro h
    obtain ⟨t,ht',he⟩ := strict_sub_witness hs ht (strictCosts_subset S T r h.1)
    exact ⟨t,ht',fun u hu => le_antisymm ((rate_shift hs ht hu.2).1.trans he)
      (rate_shift hs ht hu.1).1⟩
  · rintro ⟨t,ht',eq⟩
    exact ⟨strict_from_larger hs ht ht' (eq t ⟨ht'.le,le_rfl⟩).le,lo⟩

theorem strict_common_label (hs : StateFamily S) (ht : StateFamily T)
    (hi : (S ∩ T).Nonempty) (hr : 0 ≤ r) :
    strongRate S T r = r ∧ strictCosts S T r = Ioi r ∧ strictSubCosts S T r = Ioi r := by
  obtain ⟨X,hx,hy⟩ := hi
  have eq (u : ℝ) (hu : 0 ≤ u) : strongRate S T u = u := by
    rw [rate_closure_inter hs ht ⟨X,subset_closure hx,subset_closure hy⟩,max_eq_right hu]
  have k := strict_costs_exact hs ht r
  rw [← k.1,k.2]
  refine ⟨eq r hr,?_⟩
  have e : {e | ∃ t > r, strongRate S T t ≤ e} = Ioi r := by
    ext e
    constructor
    · rintro ⟨t,ht',b⟩
      rw [eq t (hr.trans ht'.le)] at b
      exact ht'.trans_le b
    · intro h
      exact ⟨e,h,(eq e (hr.trans (le_of_lt h))).le⟩
  exact ⟨e,e⟩

def pointwiseCosts (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {e | ∃ F : ℕ → Space m → ℝ, (∀ n, Readout m n (F n)) ∧
    (∀ n, ∀ Y ∈ T, F n Y < Real.exp (-(n:ℝ)*r)) ∧
    ∀ a > e, ∀ᶠ (n : ℕ) in atTop, ∀ X ∈ S, Real.exp (-(n:ℝ)*a) ≤ F n X}

theorem pointwise_least (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    IsLeast (pointwiseCosts S T r) (strongRate S T r) := by
  constructor
  · have pick (n : ℕ) : ∃ f, Readout m n f ∧
        (∀ X ∈ S, bestSuccess S T n r ≤ f X) ∧
        (∀ Y ∈ T, f Y ≤ Real.exp (-(n:ℝ)*r)) := best_realized hs ht n r
    choose F read lo hi using pick
    let c := Real.exp (-1)
    have pc : 0 < c := Real.exp_pos _
    have lc : c < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    refine ⟨fun n X => c * F n X,fun n => (read n).scale ⟨pc.le,lc.le⟩,?_,?_⟩
    · intro n Y hy
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hi n Y hy) pc.le)
        (mul_lt_of_lt_one_left (Real.exp_pos _) lc)
    intro a ha
    have z : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have u := (rate_tendsto hs ht r).add z
    rw [add_zero] at u
    filter_upwards [u.eventually (gt_mem_nhds ha), eventually_gt_atTop (0:ℕ)] with n hn hn'
    have np : 0 < (n:ℝ) := by exact_mod_cast hn'
    change -Real.log (bestSuccess S T n r) / n + 1 / n < a at hn
    rw [← add_div,div_lt_iff₀ np] at hn
    intro X hx
    apply le_trans _ (mul_le_mul_of_nonneg_left (lo n X hx) pc.le)
    apply (Real.le_log_iff_exp_le (mul_pos pc (best_bounds hs ht n r).1)).mp
    rw [Real.log_mul pc.ne' (best_bounds hs ht n r).1.ne',show Real.log c = -1 from Real.log_exp _]
    linarith
  · rintro e ⟨F,read,hi,lo⟩
    by_contra! bad
    obtain ⟨a,ea,ae⟩ := exists_between bad
    obtain ⟨n,hx,hn⟩ := ((lo a ea).and (eventually_gt_atTop (0:ℕ))).exists
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have fe : StrongFeasible S T n r (Real.exp (-(n:ℝ)*a)) :=
      ⟨F n,read n,hx,fun Y hy => (hi n Y hy).le⟩
    have l := Real.log_le_log (Real.exp_pos _) (fe.le_best hs)
    rw [Real.log_exp] at l
    apply ae.not_ge
    apply (rate_block hs ht hn r).trans
    rw [div_le_iff₀ np]
    linarith

end QuantumSpectral

#print axioms QuantumSpectral.strict_sub_witness
#print axioms QuantumSpectral.strict_from_larger
#print axioms QuantumSpectral.strict_costs_exact
#print axioms QuantumSpectral.strict_attained_iff
#print axioms QuantumSpectral.strict_common_label
#print axioms QuantumSpectral.pointwiseCosts
#print axioms QuantumSpectral.pointwise_least
