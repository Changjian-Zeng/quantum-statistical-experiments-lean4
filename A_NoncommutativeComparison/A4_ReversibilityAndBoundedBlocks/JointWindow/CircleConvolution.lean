import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter
open scoped InnerProductSpace ComplexConjugate
variable {f g : AddCircle (1:ℝ) → ℂ} {A B : ℝ}
local notation "μ" => @AddCircle.haarAddCircle 1 inferInstance

theorem conv_hasSum (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (k : ℤ) :
    HasSum (fun j : ℤ => fourierCoeff f j * fourierCoeff g (k-j))
      (fourierCoeff (fun t => f t * g t) k) := by
  let u := fun t => conj (fourier (-k) t * g t)
  have hu : MemLp u 2 μ := by
    apply hg.of_le
    · exact Complex.continuous_conj.comp_aestronglyMeasurable
        ((fourier (-k)).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    · filter_upwards with t
      change ‖conj (fourier (-k) t * g t)‖ ≤ ‖g t‖
      rw [Complex.norm_conj,norm_mul,show ‖fourier (-k) t‖ = 1 from Circle.norm_coe _,one_mul]
  let U := hu.toLp u
  let F := hf.toLp f
  have eval (t) : conj (u t) = fourier (-k) t * g t := by
    exact starRingEnd_self_apply _
  have target : ⟪U,F⟫_ℂ = fourierCoeff (fun t => f t * g t) k := by
    rw [L2.inner_def,fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hf.coeFn_toLp] with t ht ht'
    change ⟪hu.toLp u t,hf.toLp f t⟫_ℂ = _
    rw [ht,ht',RCLike.inner_apply',eval,smul_eq_mul,mul_assoc,mul_comm (g t)]
  have coeff (j : ℤ) : ⟪U,fourierLp 2 j⟫_ℂ = fourierCoeff g (k-j) := by
    rw [L2.inner_def,fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,coeFn_fourierLp (T := 1) 2 j] with t ht he
    change ⟪hu.toLp u t,fourierLp 2 j t⟫_ℂ = _
    rw [ht,he,RCLike.inner_apply',eval,smul_eq_mul,show -(k-j) = -k+j by omega,
      fourier_add,mul_right_comm]
  have sum := (innerSL ℂ U).hasSum (hasSum_fourier_series_L2 F)
  have c : fourierCoeff F = fourierCoeff f := fourierCoeff_congr_ae hf.coeFn_toLp
  simpa only [innerSL_apply_apply,target,inner_smul_right,c,coeff] using sum

theorem conv_coeff_zero (h : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (k : ℤ) (hk : k < 0) : fourierCoeff f k = 0 :=
  h (-k) (neg_pos.mpr hk)

theorem conv_no_negative (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (ng : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * g t ∂μ) = 0) :
    ∀ n : ℤ, 0 < n → (∫ t, fourier n t * (f t * g t) ∂μ) = 0 := by
  intro n hn
  have t (j : ℤ) : fourierCoeff f j * fourierCoeff g (-n-j) = 0 := by
    by_cases h : j < 0
    · rw [conv_coeff_zero nf _ h,zero_mul]
    · rw [conv_coeff_zero ng _ (by omega),mul_zero]
  have hs := (conv_hasSum hf hg (-n)).tsum_eq
  simp only [t,tsum_zero] at hs
  simpa only [fourierCoeff,neg_neg,smul_eq_mul] using hs.symm

theorem conv_coeff (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (ng : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * g t ∂μ) = 0) (n : ℕ) :
    fourierCoeff (fun t => f t * g t) (n:ℤ) =
      ∑ j ∈ Finset.range (n+1), fourierCoeff f (j:ℤ) * fourierCoeff g ((n-j:ℕ):ℤ) := by
  rw [← (conv_hasSum hf hg n).tsum_eq]
  let s := (Finset.range (n+1)).image (fun j : ℕ => (j:ℤ))
  rw [tsum_eq_sum (s := s) ?_]
  · unfold s
    rw [Finset.sum_image (by intro x _ y _ h; exact Int.ofNat_inj.mp h)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · intro k hk
    by_cases h : k < 0
    · rw [conv_coeff_zero nf _ h,zero_mul]
    have e : (n:ℤ) < k := by
      by_contra he
      apply hk
      exact Finset.mem_image.mpr ⟨k.toNat,Finset.mem_range.mpr (by omega),by omega⟩
    rw [conv_coeff_zero ng _ (by omega),mul_zero]

theorem conv_abs (f : AddCircle (1:ℝ) → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => ‖fourierCoeff f (j:ℤ) * z^j‖) := by
  have bound (k : ℤ) : ‖fourierCoeff f k‖ ≤ ∫ t, ‖f t‖ ∂μ := by
    unfold fourierCoeff
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,norm_mul,show ‖fourier (-k) t‖ = 1 from Circle.norm_coe _,one_mul]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (∫ t, ‖f t‖ ∂μ))
  intro j
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (bound _) (pow_nonneg (norm_nonneg _) _)

theorem conv_mul (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (ng : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * g t ∂μ) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, fourierCoeff (fun t => f t * g t) (n:ℤ) * z^n) =
      (∑' n : ℕ, fourierCoeff f (n:ℤ) * z^n) * (∑' n : ℕ, fourierCoeff g (n:ℤ) * z^n) := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (conv_abs f hz) (conv_abs g hz)]
  apply tsum_congr
  intro n
  rw [conv_coeff hf hg nf ng n,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have e : z^n = z^j * z^(n-j) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [e]
  exact mul_mul_mul_comm _ _ _ _

theorem conv_product (hf : Integrable f μ) (hg : Integrable g μ)
    (bf : ∀ᵐ t ∂μ, ‖f t‖ ≤ A) (bg : ∀ᵐ t ∂μ, ‖g t‖ ≤ B)
    (nf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    (ng : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * g t ∂μ) = 0) :
    Integrable (fun t => f t * g t) μ ∧
      (∀ᵐ t ∂μ, ‖f t * g t‖ ≤ A * B) ∧
      (∀ n : ℤ, 0 < n → (∫ t, fourier n t * (f t * g t) ∂μ) = 0) ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        (∑' n : ℕ, fourierCoeff (fun t => f t * g t) (n:ℤ) * z^n) =
          (∑' n : ℕ, fourierCoeff f (n:ℤ) * z^n) * (∑' n : ℕ, fourierCoeff g (n:ℤ) * z^n) := by
  have lf : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable A bf
  have lg : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable B bg
  refine ⟨hg.bdd_mul hf.aestronglyMeasurable bf,?_,conv_no_negative lf lg nf ng,
    fun _ hz => conv_mul lf lg nf ng hz⟩
  filter_upwards [bf,bg] with t ht hu
  rw [norm_mul]
  exact mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht)

end LieMemory
