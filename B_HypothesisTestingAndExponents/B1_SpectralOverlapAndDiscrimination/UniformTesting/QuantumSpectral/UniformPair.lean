import QuantumSpectral.Power
import QuantumSpectral.SliceRootRates

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {X Y : Space m}

theorem pair_root_exists (hx : X.PosSemidef) (hy : Y.PosSemidef) (d r : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ Tendsto (fun n : ℕ =>
      (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v) := by
  have eq : ∀ u : ℝ, compactRate (fun _ : Unit => X) (fun _ : Unit => Y) false u =
      compactRate (fun _ : Unit => X) (fun _ : Unit => Y) true u := by
    intro u
    rw [compact_finite, compact_finite]
    exact (equal_pair hx hy u).symm
  have h := (all_rates_iff_all_roots (finite_range _).isCompact (finite_range _).isCompact
    (fun _ => hx) (fun _ => hy)).mp eq d r
  simp only [Set.range_const] at h
  obtain ⟨v,hv⟩ := h
  refine ⟨v,ge_of_tendsto hv (Eventually.of_forall fun n => ?_),hv⟩
  exact Real.rpow_nonneg (blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty X) (singleton_nonempty Y) (by simpa using hx) (by simpa using hy) d r n) _

theorem curve_le_pow_limit {c f : ℕ → ℝ} (one : c 0 = 1) (nn : ∀ n, 0 ≤ c n)
    (mul : ∀ k n, c k * c n ≤ c (k+n)) (zero : c 1 = 0 → ∀ n, 0 < n → c n = 0)
    (le : ∀ n, c n ≤ 2*f n)
    {v : ℝ} (hv : 0 ≤ v) (lim : Tendsto (fun n : ℕ => (f n)^(1/(n:ℝ))) atTop (𝓝 v))
    (n : ℕ) : c n ≤ v^n := by
  have fn (i : ℕ) : 0 ≤ f i := nonneg_of_mul_nonneg_right ((nn i).trans (le i)) (by norm_num)
  refine ge_of_tendsto ((continuousAt_id.pow n).continuousWithinAt (s := Set.Ioi v))
    (eventually_mem_nhdsWithin.mono fun q qv => ?_)
  have hq : v < q := qv
  obtain ⟨t,ht,tq⟩ := exists_between hq
  have qp := hv.trans_lt hq
  have h : ∀ᶠ i in atTop, c i / q^i ≤ 1 := by
    filter_upwards [lim.eventually_le_const ht, eventually_gt_atTop (0 : ℕ),
      eventual_power_le (hv.trans_lt ht) tq 0 2] with i h hi bound
    rw [one_div] at h
    have h' := pow_le_pow_left₀ (Real.rpow_nonneg (fn i) _) h i
    rw [Real.rpow_inv_natCast_pow (fn i) hi.ne'] at h'
    rw [pow_zero,mul_one] at bound
    exact (div_le_one (pow_pos qp _)).mpr
      ((le i).trans ((mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans bound))
  refine (div_le_one (pow_pos qp n)).mp (repeat_bound (fun i => c i / q^i)
    (by simp [one]) (fun i => div_nonneg (nn i) (pow_pos qp _).le) ?_ ?_ h.frequently n)
  · intro i j
    rw [div_mul_div_comm, ← pow_add]
    exact div_le_div_of_nonneg_right (mul i j) (pow_pos qp _).le
  · intro h i hi
    rw [zero ((div_eq_zero_iff.mp h).resolve_right (pow_pos qp _).ne') i hi, zero_div]

theorem pair_curve_bounds (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (E : Blocks X) (F : Blocks Y) (d r : ℝ) (n : ℕ) :
    let c := curve (leftMass E F) (rightMass E F) d r
    c n ≤ 2 * blockLoss {X} {Y} d r n ∧ blockLoss {X} {Y} d r n ≤ 4 * c n := by
  have hs : ∀ Z ∈ ({X} : Set (Space m)), Z.PosSemidef := by simpa using hx
  have ht : ∀ Z ∈ ({Y} : Set (Space m)), Z.PosSemidef := by simpa using hy
  dsimp only [curve]
  rw [← total_powers]
  constructor
  · obtain ⟨T,he,h⟩ := block_optimal_psd isCompact_singleton isCompact_singleton
      (singleton_nonempty X) (singleton_nonempty Y) hs ht d r n
    have b := h _ (show (scale d n : ℂ) • matTensorPow X n ∈ blockRows {X} d n
      from ⟨X, rfl, rfl⟩) _ (show (scale r n : ℂ) • matTensorPow Y n ∈ blockRows {Y} r n
      from ⟨Y, rfl, rfl⟩)
    simp only [risk,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at b
    exact (weighted_lower _ _ (scale_pos d n).le (scale_pos r n).le T he).trans
      (mul_le_mul_of_nonneg_left b (by norm_num))
  · obtain ⟨T,he,h⟩ := weighted_upper (powers E n) (powers F n) (scale_pos d n).le
      (scale_pos r n).le
    have ps := positive_left (rootAt d '' {X}) n
    have pr := positive_right (rootAt r '' {Y}) n
    rw [left_root_psd _ hs] at ps
    rw [right_root_psd _ ht] at pr
    refine Allows.loss_le ps pr ((singleton_nonempty X).image _)
      ((singleton_nonempty Y).image _) ⟨T,he,?_⟩
    simp only [blockRows,Set.image_singleton,Set.mem_singleton_iff,forall_eq,risk,
      Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact h

theorem uniform_pair (hx : X.PosSemidef) (hy : Y.PosSemidef) (d r : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ Tendsto (fun n : ℕ =>
      (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → blockLoss {X} {Y} d r n ≤ 4 * v^n := by
  obtain ⟨v,hv,lim⟩ := pair_root_exists hx hy d r
  obtain ⟨a,P,nn,hp,op,e⟩ := positive_pieces hx
  obtain ⟨b,Q,mm,hq,oq,f⟩ := positive_pieces hy
  let E : Blocks X := ⟨m,a,P,nn,hp,op,e⟩
  let F : Blocks Y := ⟨m,b,Q,mm,hq,oq,f⟩
  obtain ⟨one,nnc,mul,zero⟩ := curve_spec (leftMass E F) (rightMass E F)
    (fun i => mul_nonneg (nn _) (weight_nn E F i))
    (fun i => mul_nonneg (mm _) (weight_nn E F i)) d r
  have h := pair_curve_bounds hx hy E F d r
  refine ⟨v,hv,lim,fun n _ => (h n).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (curve_le_pow_limit one nnc mul zero (fun i => (h i).1) hv lim n) (by norm_num)

end QuantumSpectral

#print axioms QuantumSpectral.pair_root_exists
#print axioms QuantumSpectral.curve_le_pow_limit
#print axioms QuantumSpectral.pair_curve_bounds
#print axioms QuantumSpectral.uniform_pair
