import QuantumSpectral.LatitudeExact

/-! Exact chord lengths in the trace norm and the sampling density bound. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder
variable {a b r : ℝ} {F : ℕ → Set (Space 2)}

theorem latitude_chord (h : a^2+b^2=1) (ha : 0 ≤ a) (hb : 0 ≤ b) (z w : Circle) :
    traceLength (latitude a b z) (latitude a b w) = 2 * (a * b * ‖(z : ℂ) - (w : ℂ)‖) := by
  let D := latitude a b z - latitude a b w
  let x := (a:ℂ) * b * ((z:ℂ) - (w:ℂ))
  have hh : D.IsHermitian := (latitude_state h z).1.isHermitian.sub
    (latitude_state h w).1.isHermitian
  have d0 : D 0 0 = 0 := by
    simp only [D, Matrix.sub_apply, latitude, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, sub_self]
  have d1 : D 1 1 = 0 := by
    have tr : D.trace = 0 := by
      rw [show D = _ from rfl, trace_sub,(latitude_state h z).2,(latitude_state h w).2,sub_self]
    rwa [Matrix.trace,Fin.sum_univ_two,diag_apply,diag_apply,d0,zero_add] at tr
  have d10 : D 1 0 = x := by
    simp only [D, Matrix.sub_apply, latitude, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    simp [x]
    ring
  have d01 : D 0 1 = star x := by
    have t := congrArg (fun M : Space 2 => M 0 1) hh.eq.symm
    rwa [conjTranspose_apply,d10] at t
  have k : D * D = (‖x‖^2 : ℝ) • (1 : Space 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk,
        d0,d1,d10,d01] <;> simp [Complex.real_smul,Complex.mul_conj',mul_comm]
  have u := traceLength_square hh (norm_nonneg _) k
  simpa only [x,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb,Nat.cast_ofNat] using u

private theorem latitude_net (h : a^2+b^2=1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ G ⊆ range (latitude a b), G.Finite ∧ G.Nonempty ∧
      ∀ X ∈ range (latitude a b), ∃ Y ∈ G, traceLength X Y < ε := by
  let U (w : Circle) := {z : Circle | 2 * (a * b * ‖(z : ℂ) - (w : ℂ)‖) < ε}
  have op (w) : IsOpen (U w) := by
    have c : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact isOpen_lt (continuous_const.mul
      (continuous_const.mul ((c.sub continuous_const).norm))) continuous_const
  have cover (z : Circle) : z ∈ U z := by simp [U,he]
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op
    (fun z _ => mem_iUnion.mpr ⟨z,cover z⟩)
  obtain ⟨w,hw,_⟩ := mem_iUnion₂.mp (hs (mem_univ (1:Circle)))
  refine ⟨latitude a b '' (s : Set Circle), image_subset_range _ _, s.finite_toSet.image _,
    ⟨_,mem_image_of_mem _ hw⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨y,hy,u⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  exact ⟨_,mem_image_of_mem _ hy,by rw [latitude_chord h ha hb]; exact u⟩

/-- At every positive mesh size some finite subfamily lies within that full
trace-norm Hausdorff distance of the latitude, with an exponent gap independent of the mesh. -/
theorem latitude_net_gap (h : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b)
    (hr : Real.exp (-r) < a^2) (ε : ℝ) (he : 0 < ε) :
    let T := range (latitude a b)
    0 < strongRate {phaseState 0} T r ∧
      ∃ G ⊆ T, G.Finite ∧ G.Nonempty ∧ hausdorffLength T G < ε ∧
        strongRate {phaseState 0} G r = 0 := by
  obtain ⟨pos,van⟩ := latitude_split h ha hb hr
  obtain ⟨G,sub,fin,ne,cov⟩ := latitude_net h ha.le hb.le (half_pos he)
  have ht := latitude_family h
  have hg : StateFamily G := ⟨ne,fun X hx => ht.2 X (sub hx)⟩
  have ct := isCompact_range (latitude_continuous a b)
  refine ⟨pos,G,sub,fin,ne,?_,van _ sub fin ne⟩
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply max_le
  · apply (directed_length_lub ht hg fin.isCompact).2
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨Y,hY,k⟩ := cov X hX
    exact (distTo_le X hY).trans k.le
  · apply (directed_length_lub hg ht ct).2
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨Y,hY,k⟩ := cov X (sub hX)
    exact (distTo_le X (sub hY)).trans k.le

theorem latitude_dense_rate (h : a^2+b^2=1) {G : Set (Space 2)}
    (hd : closure G = range (latitude a b)) (r : ℝ) :
    strongRate {phaseState 0} G r = strongRate {phaseState 0} (range (latitude a b)) r := by
  have ne : G.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,closure_empty] at hd
    exact (range_nonempty (latitude a b)).ne_empty hd.symm
  have hg : StateFamily G := ⟨ne,fun X hX => (latitude_family h).2 X
    (hd ▸ subset_closure hX)⟩
  have e := rate_closure phase_center_family hg r
  rwa [closure_singleton,hd,eq_comm] at e

/-- Any finite grids matching an asymptotic exponent E must have linear density
at least min(1, E / (-log b²)). The estimate has no mesh regularity assumption. -/
theorem latitude_density (h : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ n, F n ⊆ range (latitude a b)) (hf : ∀ n, (F n).Finite)
    {E : ℝ} (lim : Tendsto (fun n : ℕ => -Real.log (bestSuccess {phaseState 0} (F n) n r) / n)
      atTop (𝓝 E)) {t : ℝ} (ht : t < min 1 (E / (-Real.log (b^2)))) :
    ∀ᶠ n : ℕ in atTop, t < ((F n).ncard:ℝ) / n := by
  have lg : 0 < -Real.log (b^2) := neg_pos.mpr (Real.log_neg (by positivity) (by nlinarith))
  have h₁ := (lt_min_iff.mp ht).1
  have h₂ := (lt_div_iff₀ lg).mp (lt_min_iff.mp ht).2
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually (lt_mem_nhds h₂)] with n hn hn'
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (lt_div_iff₀ np).mpr
  by_cases le : (F n).ncard ≤ n
  · have hp := (latitude_sparse h (hs n) (hf n) le r).le_best phase_center_family
    have u := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at u
    have g := (lt_div_iff₀ np).mp hn'
    exact lt_of_mul_lt_mul_right (by linarith only [u,g] :
      (t*(n:ℝ))*(-Real.log (b^2)) < ((F n).ncard:ℝ)*(-Real.log (b^2))) lg.le
  · have q : (n:ℝ) < (F n).ncard := by exact_mod_cast lt_of_not_ge le
    exact (mul_lt_of_lt_one_left np h₁).trans q

end QuantumSpectral


#print axioms QuantumSpectral.latitude_chord
#print axioms QuantumSpectral.latitude_net_gap
#print axioms QuantumSpectral.latitude_dense_rate
#print axioms QuantumSpectral.latitude_density
