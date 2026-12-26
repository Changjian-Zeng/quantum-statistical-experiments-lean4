import UseExchange

/-! A two-variable Peano remainder on a family of circles. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

def arcShift (t : ℝ) (z : ℂ) : ℝ × ℝ :=
  (t*(1+z.re),t*(1+z.im))

def arcNear (z : ℂ) : Filter (ℝ × ℂ) :=
  𝓝[>] (0:ℝ) ×ˢ 𝓝[{w : ℂ | ‖w‖ = 1}] z

theorem arcShift_bound (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖arcShift t z‖ ≤ ‖t‖ * 2 := by
  have a (x : ℝ) (hx : |x| ≤ ‖z‖) : ‖t*(1+x)‖ ≤ ‖t‖ * 2 := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,Real.norm_eq_abs]
    linarith
  rw [Prod.norm_def]
  exact max_le (a _ z.abs_re_le_norm) (a _ z.abs_im_le_norm)

theorem arcShift_mem {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2)) {z : ℂ} (hz : ‖z‖ = 1) :
    arcShift t z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
  have a (x : ℝ) (hx : |x| ≤ ‖z‖) : t*(1+x) ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact ⟨mul_nonneg ht.1 (by linarith),
      (mul_le_mul_of_nonneg_left (show 1+x ≤ 2 by linarith) ht.1).trans (by linarith [ht.2])⟩
  exact ⟨a _ z.abs_re_le_norm,a _ z.abs_im_le_norm⟩

theorem arcShift_tendsto (z : ℂ) :
    Tendsto (fun x : ℝ × ℂ => arcShift x.1 x.2) (arcNear z) (𝓝 0) := by
  have h : Continuous (fun x : ℝ × ℂ => arcShift x.1 x.2) := by
    unfold arcShift
    fun_prop
  have ha : Tendsto Prod.fst (arcNear z) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hb : Tendsto Prod.snd (arcNear z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  change Tendsto _ _ (𝓝 ((0,0) : ℝ × ℝ))
  simpa [Function.comp_def,arcShift] using
    (h.tendsto (0,z)).comp (ha.prodMk_nhds hb)

theorem arcNear_unit (z : ℂ) : ∀ᶠ x in arcNear z, ‖x.2‖ = 1 :=
  tendsto_snd.eventually (show ∀ᶠ w in 𝓝[{w : ℂ | ‖w‖ = 1}] z, ‖w‖ = 1 from
    self_mem_nhdsWithin)

theorem arcShift_peano {g : ℝ × ℝ → Sq ι}
    (h : g =o[𝓝 0] (fun x => ‖x‖ ^ 2)) (z : ℂ) :
    Tendsto (fun x : ℝ × ℂ => ((x.1:ℂ)^2)⁻¹ • g (arcShift x.1 x.2))
      (arcNear z) (𝓝 0) := by
  have e : (fun x : ℝ × ℂ => ‖arcShift x.1 x.2‖ ^ 2) =O[arcNear z]
      (fun x => (x.1:ℂ)^2) := by
    apply IsBigO.of_bound 4
    filter_upwards [arcNear_unit z] with x hx
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    have b := pow_le_pow_left₀ (norm_nonneg _) (arcShift_bound x.1 hx) 2
    nlinarith
  exact ((h.comp_tendsto (arcShift_tendsto z)).trans_isBigO e).tendsto_inv_smul_nhds_zero

end QuantumCommon
