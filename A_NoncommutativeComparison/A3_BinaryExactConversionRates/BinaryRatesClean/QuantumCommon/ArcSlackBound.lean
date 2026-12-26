import QuantumCommon.ArcSlackLimit

/-! Separate the input and output congruences before absorbing a vanishing
quadratic error. Neither argument requires an invertible trial matrix. -/
namespace QuantumCommon
open Matrix QCert Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 600000

variable {I α : Type} [Fintype I] [DecidableEq I] {l : Filter α}
    {δ : ℝ} {t : α → ℝ} {P Q R f M V : α → Sq I}

private theorem arcSlack_conj {P : α → Sq I} (hp : Tendsto P l (𝓝 1)) :
    Tendsto (fun x => (P x)ᴴ) l (𝓝 1) := by
  simpa only [star_one,Matrix.star_eq_conjTranspose] using hp.star

omit [Fintype I] [DecidableEq I] in
private theorem arcSlack_cubic {t : α → ℝ} {R : α → Sq I} {A : Sq I}
    (ht : Tendsto t l (𝓝 0)) (hr : Tendsto R l (𝓝 A)) :
    Tendsto (fun x => (t x : ℂ) • R x) l (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.tendsto _).comp ht).smul hr

theorem arcSlack_lower {A : Sq I} (hd : 0 < δ) (hs : ∀ᶠ x in l, 0 < t x)
    (ht : Tendsto t l (𝓝 0)) (hp : Tendsto P l (𝓝 1)) (hr : Tendsto R l (𝓝 A))
    (hm : ∀ x, (M x).IsHermitian) (hf : ∀ x, (f x).IsHermitian)
    (he : Tendsto (fun x => ((t x:ℂ)^2)⁻¹ • (f x - V x)) l (𝓝 0))
    (ha : ∀ᶠ x in l, (P x)ᴴ * M x * P x = V x + (t x:ℂ)^3 • R x) :
    ∀ᶠ x in l, (f x - (P x)ᴴ * (M x - (t x:ℂ)^2 • ((δ:ℂ) • (1 : Sq I))) * P x).PosSemidef := by
  apply arcSlack_scaled hd hs
  · apply Eventually.of_forall
    intro x
    exact (hf x).sub (isHermitian_conjTranspose_mul_mul _
      ((hm x).sub (by simp [IsHermitian])))
  let U : Sq I := (δ : ℂ) • 1
  have h := (he.sub (arcSlack_cubic ht hr)).add
    (((arcSlack_conj hp).mul (tendsto_const_nhds (x := U))).mul hp)
  simp only [sub_zero,Matrix.one_mul,Matrix.mul_one,zero_add] at h
  apply h.congr'
  filter_upwards [hs,ha] with x hx hA
  have hn : (t x : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
  conv_rhs => rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hA,
    sub_sub_eq_add_sub,sub_add_eq_sub_sub,pow_succ _ 2,mul_smul]
  conv_rhs => rw [add_sub_right_comm,add_sub_right_comm,smul_add,smul_sub,
    inv_smul_smul₀ hn,inv_smul_smul₀ hn]

theorem arcSlack_upper {A : Sq I} (hd : 0 < δ) (hs : ∀ᶠ x in l, 0 < t x)
    (ht : Tendsto t l (𝓝 0)) (hq : Tendsto Q l (𝓝 1)) (hr : Tendsto R l (𝓝 A))
    (hm : ∀ x, (M x).IsHermitian) (hf : ∀ x, (f x).IsHermitian)
    (he : Tendsto (fun x => ((t x:ℂ)^2)⁻¹ • (f x - V x)) l (𝓝 0))
    (ha : ∀ᶠ x in l, (Q x)ᴴ * V x * Q x = M x + (t x:ℂ)^3 • R x) :
    ∀ᶠ x in l, (M x + (t x:ℂ)^2 • ((δ:ℂ) • (1 : Sq I)) - (Q x)ᴴ * f x * Q x).PosSemidef := by
  apply arcSlack_scaled hd hs
  · apply Eventually.of_forall
    intro x
    exact ((hm x).add (by simp [IsHermitian])).sub (isHermitian_conjTranspose_mul_mul _ (hf x))
  let U : Sq I := (δ : ℂ) • 1
  have h := ((tendsto_const_nhds (x := U)).sub (arcSlack_cubic ht hr)).sub
    (((arcSlack_conj hq).mul he).mul hq)
  simp only [sub_zero,Matrix.mul_zero,Matrix.zero_mul] at h
  apply h.congr'
  filter_upwards [hs,ha] with x hx hA
  have hn : (t x : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
  have hB : (Q x)ᴴ * f x * Q x =
      M x + (t x:ℂ)^3 • R x + (Q x)ᴴ * (f x - V x) * Q x := by
    rw [← hA,Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel]
  rw [hB,sub_add_eq_sub_sub,add_sub_add_left_eq_sub,pow_succ _ 2,mul_smul,
    Matrix.mul_smul,Matrix.smul_mul]
  conv_rhs => rw [smul_sub,smul_sub,inv_smul_smul₀ hn,inv_smul_smul₀ hn]

end QuantumCommon
