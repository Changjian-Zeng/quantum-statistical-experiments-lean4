import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {f : AddCircle (1:ℝ) → ℂ} {r : ℝ}
local notation "μ" => @AddCircle.haarAddCircle 1 inferInstance

def radialTrace (f : AddCircle (1:ℝ) → ℂ) (r : ℝ) (t : AddCircle (1:ℝ)) :=
  ∑' n : ℕ, fourierCoeff f (n:ℤ) * ((r:ℂ) * fourier 1 t)^n

theorem radial_character (n : ℕ) (t : AddCircle (1:ℝ)) :
    fourier (n:ℤ) t = fourier 1 t ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n h => rw [Nat.cast_succ,fourier_add,h,pow_succ]

theorem radial_majorant (f : AddCircle (1:ℝ) → ℂ)
    (hr : 0 ≤ r) (n : ℕ) (t : AddCircle (1:ℝ)) :
    ‖fourierCoeff f (n:ℤ) * ((r:ℂ) * fourier 1 t)^n‖ ≤ (∫ u, ‖f u‖ ∂μ) * r^n := by
  rw [norm_mul,norm_pow,norm_mul,show ‖(r:ℂ)‖ = r by simp [abs_of_nonneg hr],
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _,mul_one]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  unfold fourierCoeff
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul,norm_mul,show ‖fourier (-(n:ℤ)) u‖ = 1 from Circle.norm_coe _,one_mul]

theorem radial_continuous (f : AddCircle (1:ℝ) → ℂ) (hr : 0 ≤ r) (hl : r < 1) :
    Continuous (radialTrace f r) := by
  refine continuous_tsum (fun n => ?_)
    ((summable_geometric_of_lt_one hr hl).mul_left (∫ u, ‖f u‖ ∂μ)) (radial_majorant f hr)
  exact continuous_const.mul ((continuous_const.mul (fourier 1).continuous).pow n)

theorem radial_memLp (f : AddCircle (1:ℝ) → ℂ) (hr : 0 ≤ r) (hl : r < 1) :
    MemLp (radialTrace f r) 2 μ :=
  (radial_continuous f hr hl).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem radial_coeff (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (hr : 0 ≤ r) (hl : r < 1) :
    fourierCoeff (radialTrace f r) =
      fun k : ℤ => fourierCoeff f k * (r:ℂ)^k.toNat := by
  apply fourierCoeff_eq_of_hasSum
  intro t
  have bound := (summable_geometric_of_lt_one hr hl).mul_left (∫ u, ‖f u‖ ∂μ)
  have sum : Summable (fun n : ℕ => fourierCoeff f (n:ℤ) * ((r:ℂ) * fourier 1 t)^n) :=
    bound.of_norm_bounded (fun n => radial_majorant f hr n t)
  have vanish (k : ℤ) (hk : k ∉ Set.range (fun n : ℕ => (n:ℤ))) :
      fourier k t • (fourierCoeff f k * (r:ℂ)^k.toNat) = 0 := by
    have h : k < 0 := by
      by_contra he
      exact hk ⟨k.toNat,Int.toNat_of_nonneg (le_of_not_gt he)⟩
    have h0 : fourierCoeff f k = 0 := nf (-k) (neg_pos.mpr h)
    rw [h0,zero_mul,smul_zero]
  have inj : Function.Injective (fun n : ℕ => (n:ℤ)) := fun _ _ h => Int.ofNat_inj.mp h
  apply (inj.hasSum_iff vanish).mp
  have e : (fun k : ℤ => fourier k t • (fourierCoeff f k * (r:ℂ)^k.toNat)) ∘
      (fun n : ℕ => (n:ℤ)) = (fun n : ℕ => fourierCoeff f (n:ℤ) * ((r:ℂ) * fourier 1 t)^n) := by
    funext n
    rw [Function.comp_apply,Int.toNat_natCast,radial_character,smul_eq_mul,mul_pow]
    ring
  rw [e]
  exact sum.hasSum

theorem radial_parseval (hf : MemLp f 2 μ) :
    HasSum (fun k : ℤ => ‖fourierCoeff f k‖^2) (∫ t, ‖f t‖^2 ∂μ) := by
  have h := hasSum_sq_fourierCoeff (hf.toLp f)
  rw [fourierCoeff_congr_ae hf.coeFn_toLp] at h
  have e : (∫ t, ‖hf.toLp f t‖^2 ∂μ) = ∫ t, ‖f t‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  rw [e] at h
  exact h

theorem radial_error (hf : MemLp f 2 μ)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (hr : 0 ≤ r) (hl : r < 1) :
    (∫ t, ‖radialTrace f r t - f t‖^2 ∂μ) =
      ∑' k : ℤ, ‖fourierCoeff f k * ((r:ℂ)^k.toNat - 1)‖^2 := by
  have h := radial_memLp f hr hl
  have e (k : ℤ) : fourierCoeff (radialTrace f r - f) k =
      fourierCoeff f k * ((r:ℂ)^k.toNat - 1) := by
    have a : fourierCoeff (radialTrace f r - f) k =
        fourierCoeff (radialTrace f r) k - fourierCoeff f k := by
      simp only [fourierCoeff,Pi.sub_apply,smul_sub]
      exact integral_sub ((h.integrable (by norm_num)).fourier_smul _)
        ((hf.integrable (by norm_num)).fourier_smul _)
    rw [a,radial_coeff nf hr hl,mul_sub,mul_one]
  change (∫ t, ‖(radialTrace f r - f) t‖^2 ∂μ) = _
  rw [← (radial_parseval (h.sub hf)).tsum_eq]
  simp only [e]

theorem radial_near_one : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 ≤ r ∧ r < 1 :=
  ((show ∀ᶠ r in 𝓝 (1:ℝ), 0 < r from lt_mem_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono fun _ h => ⟨h.1.le,h.2⟩

theorem radial_l2 (hf : MemLp f 2 μ)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0) :
    Tendsto (fun r : ℝ => ∫ t, ‖radialTrace f r t - f t‖^2 ∂μ) (𝓝[<] 1) (𝓝 0) := by
  let a := fun (r : ℝ) (k : ℤ) => ‖fourierCoeff f k * ((r:ℂ)^k.toNat - 1)‖^2
  have lim (k : ℤ) : Tendsto (fun r => a r k) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h : Continuous (fun r => a r k) := by unfold a; fun_prop
    simpa [a] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio (1:ℝ)) (h.tendsto 1))
  have bound : ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ k, ‖a r k‖ ≤ ‖fourierCoeff f k‖^2 := by
    filter_upwards [radial_near_one] with r hr k
    have h : ‖(r:ℂ)^k.toNat - 1‖ ≤ 1 := by
      have m := pow_nonneg hr.1 k.toNat
      have n := pow_le_one₀ hr.1 hr.2.le (n := k.toNat)
      rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub]
      have real_abs (x : ℝ) : ‖(x:ℂ)‖ = |x| := by simp
      rw [real_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold a
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) h) _
  have t := tendsto_tsum_of_dominated_convergence (f := a) (g := fun _ => 0)
    (radial_parseval hf).summable lim bound
  rw [tsum_zero] at t
  exact t.congr' (radial_near_one.mono fun _ h => (radial_error hf nf h.1 h.2).symm)

theorem radial_boundary (hf : MemLp f 2 μ)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0) :
    (∀ r : ℝ, 0 ≤ r → r < 1 → MemLp (radialTrace f r) 2 μ) ∧
    Tendsto (fun r : ℝ => ∫ t, ‖radialTrace f r t - f t‖^2 ∂μ) (𝓝[<] 1) (𝓝 0) :=
  ⟨fun _ hr hl => radial_memLp f hr hl,radial_l2 hf nf⟩

end LieMemory
