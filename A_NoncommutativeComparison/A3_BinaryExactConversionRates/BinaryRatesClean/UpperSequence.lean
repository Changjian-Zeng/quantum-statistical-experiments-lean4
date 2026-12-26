import ReadMatrix

noncomputable section
namespace CircleRead
open BlockDiagMemory QCert QuantumCommon Matrix RegularBridge CircleLimits Filter Topology Metric
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

theorem upper_sequence {D : Type} [Fintype D] [DecidableEq D]
    (A : ℕ → Sq D) (p : ∀ n, (A n).PosDef) (B : Sq D) (b : B.PosDef)
    (h : ∀ x : D → ℂ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (star x ⬝ᵥ A n *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re + ε)
    (δ : ℝ) (d : 0 < δ) : ∀ᶠ n in atTop, A n ≤ Real.exp δ • B := by
  let C := Real.exp δ • B
  let K := ∑ i, ((B i i).re + 1)
  have diag : ∀ᶠ n in atTop, ∀ i, (A n i i).re ≤ (B i i).re + 1 := by
    apply eventually_all.mpr
    intro i
    simpa using h (Pi.single i 1) 1 one_pos
  have bound : ∀ᶠ n in atTop, ∀ i j, ‖A n i j‖ ≤ K := by
    filter_upwards [diag] with n hn
    have u : A n ≤ (A n).trace.re • (1 : Sq D) := by
      simpa only [Complex.coe_smul] using
        (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one (p n).posSemidef)
    intro i j
    refine (entry_control (p n).posSemidef u i j).trans ?_
    rw [Matrix.trace,Complex.re_sum]
    exact Finset.sum_le_sum fun i _ => hn i
  let S := sphere (0 : D → ℂ) 1
  have k : IsCompact S := isCompact_sphere _ _
  have u : ∀ᶠ z : ℕ × (D → ℂ) in atTop ×ˢ 𝓝ˢ S,
      quad (A z.1) z.2 ≤ quad C z.2 := by
    apply k.mem_prod_nhdsSet_of_forall
    intro y hy
    have ne : y ≠ 0 := by intro e; simp [S,e] at hy
    have lt : quad B y < quad C y := by
      have q := (Complex.pos_iff.mp (b.dotProduct_mulVec_pos ne)).1
      unfold C quad
      rw [smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact lt_mul_of_one_lt_left q (Real.one_lt_exp_iff.mpr d)
    let ε := (quad C y - quad B y) / 2
    have py : 0 < ε := half_pos (sub_pos.mpr lt)
    let r := fun x : D → ℂ => ∑ i, ∑ j, ‖star (x i) * x j - star (y i) * y j‖ * K
    have cr : Continuous r := by unfold r; fun_prop
    have cc : Continuous (quad C) := by
      unfold quad mulVec dotProduct
      fun_prop
    have v : ∀ᶠ x in 𝓝 y, r x + (quad B y + ε) < quad C x := by
      apply (isOpen_lt (cr.add continuous_const) cc).mem_nhds
      change r y + (quad B y + ε) < quad C y
      rw [show r y = 0 by simp [r]]
      unfold ε
      linarith
    have a : ∀ᶠ n in atTop, quad (A n) y ≤ quad B y + ε := h y ε py
    filter_upwards [tendsto_fst.eventually bound, tendsto_fst.eventually a,
      tendsto_snd.eventually v] with z bz az vz
    have qz := (abs_le.mp (quad_delta bz z.2 y)).2
    exact (sub_le_iff_le_add.mp qz).trans
      ((add_le_add_right az (r z.2)).trans vz.le)
  filter_upwards [u.curry] with n hn
  apply read_le (p n).1 (b.smul (Real.exp_pos δ)).1
  intro x
  change quad (A n) x ≤ quad C x
  by_cases hx : x = 0
  · simp [hx,quad]
  have px : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have xs : ‖x‖⁻¹ • x ∈ S := by
    rw [show S = sphere (0 : D → ℂ) 1 from rfl, mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr px).le, inv_mul_cancel₀ px.ne']
  have v : quad (A n) (‖x‖⁻¹ • x) ≤ quad C (‖x‖⁻¹ • x) := hn.self_of_nhdsSet _ xs
  rw [quad_scale,quad_scale] at v
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < (‖x‖⁻¹)^2)).mp v

end CircleRead
#print axioms CircleRead.upper_sequence
