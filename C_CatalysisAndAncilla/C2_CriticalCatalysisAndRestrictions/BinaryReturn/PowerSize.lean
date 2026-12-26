import PowerExclusive
import ScoreSize

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1700000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V S T G H : Matrix O O ℂ} {s P : ℝ} {χ : ℝ → ℝ}

def Limited (X Y : Matrix I I ℂ) (S T G H : Matrix O O ℂ) (χ : ℝ → ℝ) (s P : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R], Fintype.card R ≤ (Fintype.card (I × Bool))^2+1 → ∀ (x y : Bool → ℂ) (u v : R → Bool → ℂ)
    (K : R → Matrix (Bool × O) (I × Bool) ℂ),
    rayInner x x = 1 → rayInner y y = 1 → rayInner x y ≠ 0 →
    ‖rayInner x y‖ ≤ 1 → 0 < χ ‖rayInner x y‖ →
    (∀ r, rayInner (u r) (u r) = 1) → (∀ r, rayInner (v r) (v r) = 1) →
    (∀ r, rayInner (u r) (v r) ≠ 0) → (∀ r, ‖rayInner (u r) (v r)‖ ≤ 1) →
    ∑ r, (K r)ᴴ * K r = 1 →
    (∀ r, lands S (u r) (branch X x (K r))) →
    (∀ r, lands T (v r) (branch Y y (K r))) →
    χ ‖rayInner x y‖ * P ≤ ∑ r, χ ‖rayInner (u r) (v r)‖ *
      score s (value G (u r) (branch X x (K r))) (value H (v r) (branch Y y (K r)))


theorem score_scale {a b c : ℝ} (r : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    score s (c*a) (c*b) = c * score s a b := by
  by_cases z : s = 0
  · simp [score,z]
  rcases hc.eq_or_lt with e|p
  · simp [score,z,← e,Real.zero_rpow (sub_pos.mpr r).ne']
  rw [score,score,ite_eq_right z,ite_eq_right z,Real.mul_rpow hc ha,
    Real.mul_rpow hc hb,mul_mul_mul_comm,← Real.rpow_add p,sub_add_cancel,Real.rpow_one]
  ring

omit [DecidableEq O] in
theorem scale_range {u : Bool → ℂ} {B : Matrix (Bool × O) (Bool × O) ℂ}
    (hs : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (h : lands S u B) :
    lands S u (c • B) := by
  obtain ⟨A,d,ha,hd,e,f⟩ := h
  have z := mul_nonneg hc hd.le
  refine ⟨c • A,c*d+1,ha.smul hc,by linarith,?_,?_⟩
  · have y := smul_le_smul_of_nonneg_left e hc
    rw [smul_smul] at y
    exact y.trans (smul_le_smul_of_nonneg_right (by linarith) hs.nonneg)
  rw [f]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.smul_apply,kronecker_apply,Complex.real_smul]
  ring

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem scale_branch (X : Matrix I I ℂ) (x : Bool → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (K : Matrix (Bool × O) (I × Bool) ℂ) :
    branch X x (√c • K) = c • branch X x K := by
  simp only [branch,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_self_sqrt hc]

theorem scale_value (G : Matrix O O ℂ) (x : Bool → ℂ) (c : ℝ)
    (B : Matrix (Bool × O) (Bool × O) ℂ) : value G x (c • B) = c * value G x B := by
  simp only [value,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul]

theorem limited_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hs : S.PosSemidef) (ht : T.PosSemidef) (g : G.PosSemidef) (h : H.PosSemidef)
    (r : s < 1) :
    Limited X Y S T G H χ s P ↔ Bound X Y S T G H χ s P := by
  refine ⟨?_,fun b R f _ => b R⟩
  intro b R f x y u v K l m nz a p hu hv c d tp i j
  let w (t : R) := χ ‖rayInner (u t) (v t)‖ *
    score s (value G (u t) (branch X x (K t))) (value H (v t) (branch Y y (K t)))
  obtain ⟨D,z,zp,km,wm,sz⟩ := FlagOrder.preserve K tp w
  let F (t : D) := √(z t) • K t
  have op (t : D) : (F t)ᴴ * F t = z t • ((K t)ᴴ * K t) := by
    simp only [F,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_self_sqrt (zp t t.property)]
  have t : ∑ r, (F r)ᴴ * F r = 1 := by
    simp only [op]
    rwa [Finset.sum_coe_sort D (fun i => z i • ((K i)ᴴ * K i))]
  have e := b D (by simpa using sz) x y (fun r => u r) (fun r => v r) F l m nz a p
    (fun r => hu r) (fun r => hv r) (fun r => c r) (fun r => d r) t
    (fun r => by
      rw [show F r = √(z r) • K r from rfl,scale_branch _ _ (zp r r.property)]
      exact scale_range hs (zp r r.property) (i r))
    (fun r => by
      rw [show F r = √(z r) • K r from rfl,scale_branch _ _ (zp r r.property)]
      exact scale_range ht (zp r r.property) (j r))
  refine e.trans_eq ?_
  change _ = ∑ i, w i
  rw [← wm,← Finset.sum_coe_sort D (fun i => z i * w i)]
  apply Finset.sum_congr rfl
  intro k _
  have l₀ : 0 ≤ value G (u k) (branch X x (K k)) := value_pos (u := u k) g ((hx.kronecker (posSemidef_vecMulVec_self_star x)).mul_mul_conjTranspose_same (K k))
  have l₁ : 0 ≤ value H (v k) (branch Y y (K k)) := value_pos (u := v k) h ((hy.kronecker (posSemidef_vecMulVec_self_star y)).mul_mul_conjTranspose_same (K k))
  simp only [F,w,scale_branch _ _ (zp k k.property),scale_value]
  rw [score_scale r l₀ l₁ (zp k k.property),mul_left_comm]

end FlagPowers
