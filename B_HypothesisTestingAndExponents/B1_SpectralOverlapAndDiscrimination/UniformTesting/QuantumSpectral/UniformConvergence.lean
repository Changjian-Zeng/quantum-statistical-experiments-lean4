import QuantumSpectral.UniformJoint
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Uniform convergence of the single-pair roots over compact families of data. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

theorem pair_mul_bound {m : ℕ} {X Y : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (d r : ℝ) (n k : ℕ) :
    blockLoss {X} {Y} d r n * blockLoss {X} {Y} d r k ≤
      32 * blockLoss {X} {Y} d r (n+k) := by
  obtain ⟨a,P,nn,hp,op,e⟩ := positive_pieces hx
  obtain ⟨b,Q,mm,hq,oq,f⟩ := positive_pieces hy
  let E : Blocks X := ⟨m,a,P,nn,hp,op,e⟩
  let F : Blocks Y := ⟨m,b,Q,mm,hq,oq,f⟩
  obtain ⟨_,nnc,mul,_⟩ := curve_spec (leftMass E F) (rightMass E F)
    (fun i => mul_nonneg (nn _) (weight_nn E F i))
    (fun i => mul_nonneg (mm _) (weight_nn E F i)) d r
  have h := pair_curve_bounds hx hy E F d r
  have z := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty X) (singleton_nonempty Y)
    (by simpa using hx) (by simpa using hy) d r k
  refine (mul_le_mul (h n).2 (h k).2 z (mul_nonneg (by norm_num) (nnc n))).trans ?_
  linarith only [mul n k,(h (n+k)).1]

private theorem propagate_interval {f : ℕ → ℝ} {C b : ℝ} {N : ℕ}
    (hc : 0 < C) (hb : 0 < b) (hn : 0 < N)
    (add : ∀ i j, f i * f j ≤ C * f (i+j))
    (init : ∀ i ∈ Icc N (2*N), C*b^i ≤ f i) :
    ∀ i ≥ N, C*b^i ≤ f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases small : i ≤ 2*N
    · exact init i ⟨hi,small⟩
    have hN := init N (show N ∈ Icc N (2*N) from ⟨le_rfl,by omega⟩)
    have hK := ih (i-N) (by omega) (by omega)
    have total := (mul_le_mul hN hK (by positivity) ((by positivity : 0 ≤ C*b^N).trans hN)).trans
      (add N (i-N))
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hi,mul_assoc] at total
    exact (mul_le_mul_iff_right₀ hc).mp total

variable {Z : Type} [TopologicalSpace Z]

/-- One finite interval of uniform lower estimates suffices, because
the lower estimate propagates to sums of lengths. -/
theorem locally_uniform_roots {f : ℕ → Z → ℝ} {v : Z → ℝ}
    (cf : ∀ n, Continuous (f n)) (cv : Continuous v)
    (nn : ∀ n z, 0 ≤ f n z) (nv : ∀ z, 0 ≤ v z)
    (lim : ∀ z, Tendsto (fun n : ℕ => (f n z)^(1/(n:ℝ))) atTop (𝓝 (v z)))
    {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D)
    (add : ∀ z i j, f i z * f j z ≤ C * f (i+j) z)
    (top : ∀ z n, 0 < n → f n z ≤ D * (v z)^n) :
    TendstoLocallyUniformly (fun (n : ℕ) z => (f n z)^(1/(n:ℝ))) v atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε he z
  let b := max 0 (v z - ε/3)
  have bp : 0 ≤ b := le_max_left _ _
  have localLow : ∃ U ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, ∀ w ∈ U, b^n ≤ f n w := by
    rcases bp.eq_or_lt with z0|pos
    · refine ⟨univ,univ_mem,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn w _
      rw [← z0,zero_pow hn.ne']
      exact nn _ _
    have lt : b < v z := by
      have e := max_eq_right (show 0 ≤ v z - ε/3 from le_of_lt ((lt_max_iff.mp pos).resolve_left
        (lt_irrefl _)))
      unfold b
      rw [e]
      linarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((eventually_gt_atTop (0:ℕ)).and
        (eventual_lower_multiple (fun n => nn n z) (lim z) pos lt C))
    let U := {w : Z | ∀ i ∈ Icc N (2*N), C*b^i < f i w}
    have hu : U ∈ 𝓝 z := by
      change ∀ᶠ w in 𝓝 z, ∀ i ∈ Icc N (2*N), C*b^i < f i w
      exact (eventually_all_finite (finite_Icc _ _)).mpr fun i hi =>
        ((cf i).tendsto z).eventually_const_lt (hN i hi.1).2
    refine ⟨U,hu,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn w hw
    exact (le_mul_of_one_le_left (pow_nonneg bp n) hc).trans
      (propagate_interval (zero_lt_one.trans_le hc) pos (hN N le_rfl).1 (add w)
        (fun i hi => (hw i hi).le) n hn)
  obtain ⟨U,hu,lower⟩ := localLow
  let q := v z + ε/3
  let u := q + ε/3
  have qp : 0 < q := by unfold q; linarith [nv z]
  have qu : q < u := by unfold u; linarith
  let W := {w : Z | v z - ε/3 < v w ∧ v w < q}
  have hw : W ∈ 𝓝 z :=
    ((cv.tendsto z).eventually_const_lt (show v z - ε/3 < v z by linarith)).and
      ((cv.tendsto z).eventually_lt_const (show v z < q by unfold q; linarith))
  refine ⟨U ∩ W,inter_mem hu hw,?_⟩
  filter_upwards [lower,eventually_gt_atTop (0:ℕ),eventual_power_le qp qu 0 D]
    with n low hn ub w h
  have hw' : v z - ε/3 < v w ∧ v w < q := h.2
  rw [pow_zero,mul_one] at ub
  have htop := (top w n hn).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nv w) hw'.2.le n) hd).trans ub)
  have g := Real.rpow_le_rpow (pow_nonneg bp n) (low w h.1) (by positivity : 0 ≤ (n:ℝ)⁻¹)
  have k := Real.rpow_le_rpow (nn n w) htop (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast bp hn.ne'] at g
  rw [Real.pow_rpow_inv_natCast (qp.trans qu).le hn.ne'] at k
  have low' : v z - ε/3 ≤ (f n w)^((n:ℝ)⁻¹) := (le_max_right _ _).trans g
  dsimp only [u,q] at hw' k
  rw [Real.dist_eq,abs_lt,one_div]
  constructor <;> linarith

variable {m : ℕ} {X Y : Z → Space m} {d r v : Z → ℝ}
    (hx : ∀ z, (X z).PosSemidef) (hy : ∀ z, (Y z).PosSemidef)
    (cx : Continuous X) (cy : Continuous Y) (cd : Continuous d) (cr : Continuous r)
    (hlim : ∀ z, Tendsto (fun n : ℕ =>
      (blockLoss {X z} {Y z} (d z) (r z) n)^(1/(n:ℝ))) atTop (𝓝 (v z)))
include hx hy cx cy cd cr

include hlim in
theorem pair_roots_locally_uniform :
    TendstoLocallyUniformly (fun (n : ℕ) z =>
      (blockLoss {X z} {Y z} (d z) (r z) n)^(1/(n:ℝ))) v atTop := by
  have h (z : Z) : 0 ≤ v z ∧ ∀ n : ℕ, 0 < n →
      blockLoss {X z} {Y z} (d z) (r z) n ≤ 4 * (v z)^n := by
    obtain ⟨w,hw,hl,b⟩ := uniform_pair (hx z) (hy z) (d z) (r z)
    rw [tendsto_nhds_unique (hlim z) hl]
    exact ⟨hw,b⟩
  have nn (n : ℕ) (z : Z) := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty (X z)) (singleton_nonempty (Y z))
    (by simpa using hx z) (by simpa using hy z) (d z) (r z) n
  exact locally_uniform_roots (pair_block_continuous hx hy cx cy cd cr)
    (pair_root_continuous hx hy cx cy cd cr hlim) nn (fun z => (h z).1) hlim
    (show (1:ℝ) ≤ 32 by norm_num) (show (0:ℝ) ≤ 4 by norm_num)
    (fun z => pair_mul_bound (hx z) (hy z) (d z) (r z)) (fun z => (h z).2)

/-- The two PSD labels and both real weights may vary continuously on
the same compact space. No commutation or support condition is needed. -/
theorem pair_roots_uniform [CompactSpace Z] :
    ∃ w : Z → ℝ, Continuous w ∧
      TendstoUniformly (fun (n : ℕ) z =>
        (blockLoss {X z} {Y z} (d z) (r z) n)^(1/(n:ℝ))) w atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z,
        (max 0 (w z - ε))^n ≤ blockLoss {X z} {Y z} (d z) (r z) n ∧
          blockLoss {X z} {Y z} (d z) (r z) n ≤ (w z + ε)^n := by
  choose w hw hl using fun z => pair_root_exists (hx z) (hy z) (d z) (r z)
  have uni := tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    (pair_roots_locally_uniform hx hy cx cy cd cr hl)
  refine ⟨w,pair_root_continuous hx hy cx cy cd cr hl,uni,fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp uni ε hε,eventually_gt_atTop (0:ℕ)]
    with n h hn z
  have nn := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty (X z)) (singleton_nonempty (Y z))
    (by simpa using hx z) (by simpa using hy z) (d z) (r z) n
  have l := h z
  rw [Real.dist_eq,abs_lt,one_div] at l
  have root := Real.rpow_nonneg nn (n:ℝ)⁻¹
  have low := pow_le_pow_left₀ (show 0 ≤ max 0 (w z - ε) from le_max_left _ _)
    (max_le root (by linarith)) n
  have high := pow_le_pow_left₀ root (show _ ≤ w z + ε by linarith) n
  rw [Real.rpow_inv_natCast_pow nn hn.ne'] at low high
  exact ⟨low,high⟩

end QuantumSpectral

#print axioms QuantumSpectral.pair_mul_bound
#print axioms QuantumSpectral.locally_uniform_roots
#print axioms QuantumSpectral.pair_roots_locally_uniform
#print axioms QuantumSpectral.pair_roots_uniform
