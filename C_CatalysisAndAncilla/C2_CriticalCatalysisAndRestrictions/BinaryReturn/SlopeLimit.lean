import SlopeOrder

noncomputable section
namespace FlagSlopes
open Matrix QuantumFlags FlagCriteria Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1300000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem trace_bound (h : U.PosSemidef) {δ : ℝ} (d : U.trace.re ≤ δ) :
    U ≤ δ • (1 : Matrix O O ℂ) := by
  let D := diagonal fun i => (h.isHermitian.eigenvalues i : ℂ)
  let F : Matrix O O ℂ := h.isHermitian.eigenvectorUnitary
  have adj : F * Fᴴ = 1 := Unitary.mul_star_self_of_mem h.isHermitian.eigenvectorUnitary.2
  have spec : U = F * D * Fᴴ := by
    have a := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at a
    exact a
  have b (i : O) : h.isHermitian.eigenvalues i ≤ δ := by
    apply le_trans _ d
    rw [h.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
    exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)
  have a : (δ • (1 : Matrix O O ℂ) - D).PosSemidef := by
    rw [show δ • (1 : Matrix O O ℂ) - D =
      diagonal (fun i => ((δ-h.isHermitian.eigenvalues i:ℝ):ℂ)) from by
        ext i j
        by_cases e : i = j <;> simp [D,e,Complex.real_smul]]
    exact posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast sub_nonneg.mpr (b i)
  have w := (a.mul_mul_conjTranspose_same F).nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,← spec,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    adj,sub_nonneg] at w

theorem order_bounds (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tr : V.trace = U.trace) {δ : ℝ} (d : (CFC.abs (V-U)).trace.re / 2 ≤ δ) :
    U - δ • (1 : Matrix O O ℂ) ≤ V ∧ V - δ • (1 : Matrix O O ℂ) ≤ U := by
  obtain ⟨A,B,e,ha,hb,ta,tb⟩ := trace_parts (V-U) (hv.isHermitian.sub hu.isHermitian)
    (by rw [trace_sub,tr,sub_self])
  have a := trace_bound ha (ta.le.trans d)
  have b := trace_bound hb (tb.le.trans d)
  have t : V ≤ U + δ • (1 : Matrix O O ℂ) := by
    rw [← sub_le_iff_le_add',e]
    exact (sub_le_self A hb.nonneg).trans a
  have w : U ≤ V + δ • (1 : Matrix O O ℂ) := by
    rw [← sub_le_iff_le_add',← neg_sub V U,e,neg_sub]
    exact (sub_le_self B ha.nonneg).trans b
  exact ⟨sub_le_iff_le_add.mpr w,sub_le_iff_le_add.mpr t⟩

omit [Fintype I] [DecidableEq I] in
theorem ratio_limit (hu : U.PosSemidef) (tu : U.trace = 1)
    (h : Approximate (fun T => Ratio X Y T V) U) : Ratio X Y U V := by
  have lim (A : Matrix O O ℂ) :
      Tendsto (fun δ : ℝ => A - δ • (1 : Matrix O O ℂ)) (𝓝[>] 0) (𝓝 A) := by
    simpa only [zero_smul,sub_zero] using
      (tendsto_const_nhds (x := A)).sub
        (tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id.smul (tendsto_const_nhds (x := (1 : Matrix O O ℂ)))) :
          Tendsto (fun δ : ℝ => δ • (1 : Matrix O O ℂ)) (𝓝[>] 0) (𝓝 ((0:ℝ) • (1:Matrix O O ℂ))))
  constructor
  · intro r hr p
    apply le_of_tendsto ((tendsto_const_nhds (x := r)).smul (lim U))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
    exact (smul_le_smul_of_nonneg_left (order_bounds hu hT (tT.trans tu.symm) d).1 hr).trans
      (e.1 _ hr p)
  intro r hr p
  apply le_of_tendsto (lim (r • V))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
  exact (sub_le_sub (e.2 _ hr p) le_rfl).trans (order_bounds hu hT (tT.trans tu.symm) d).2

theorem classical_limit (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (tu : U.trace = 1)
    (h : Approximate (fun T => HasClassicalReturn X Y T V) U) : Ratio X Y U V := by
  apply ratio_limit hu tu
  intro δ hδ
  obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
  exact ⟨T,hT,tT,d,classical_ratio hx hy e⟩

end FlagSlopes
