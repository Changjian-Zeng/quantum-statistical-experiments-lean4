import SpinFar

noncomputable section
namespace SpinLattice
open Real Filter SpinGrouped
set_option maxHeartbeats 1200000

theorem widths {ρ η τ a b : ℝ} (hr : 0 < ρ) (he : 0 < η)
    (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, ρ*n ≤ (h:ℝ) →
      ∀ d : ℝ, d ≤ α*(n:ℝ)^((1:ℝ)/3) → ∃ L : ℝ, 0 < L ∧ L^3 = (h:ℝ) ∧
      4*(a+b)*log ((n:ℝ)+1) ≤ η*L ∧ (2+τ)*d+2 < η*L ∧ (τ+10)*d+4 ≤ ρ*h := by
  let R := ρ^((1:ℝ)/3)
  let α := min (η*R/(4+τ)) (ρ^2/(τ+14))
  have rp : 0 < R := by unfold R; positivity
  have ap : 0 < α := by unfold α; positivity
  have au : α*(4+τ) ≤ η*R := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have av : α*(τ+14) ≤ ρ^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨α,ap,?_⟩
  filter_upwards [eventually_ready ap zero_lt_one (show 0 < 4*(a+b) by positivity),
    eventually_ge_atTop (1:ℕ)] with n ready hn
  intro h h₀ d hd
  let x := (n:ℝ)^((1:ℝ)/3)
  let L := (h:ℝ)^((1:ℝ)/3)
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (h:ℝ) := (mul_pos hr (zero_lt_one.trans_le np)).trans_le h₀
  have xp : 0 ≤ x := by unfold x; positivity
  have le : x ≤ (n:ℝ) := by
    exact (rpow_le_rpow_of_exponent_le np (show (1:ℝ)/3 ≤ 1 by norm_num)).trans_eq (rpow_one _)
  have lx : R*x ≤ L := by
    unfold R x L
    rw [← mul_rpow hr.le (by positivity)]
    exact rpow_le_rpow (by positivity) h₀ (by norm_num)
  have top : (4+τ)*(α*x) ≤ η*L := by
    apply le_trans _ (mul_le_mul_of_nonneg_left lx he.le)
    linarith only [mul_le_mul_of_nonneg_right au xp]
  have bottom : 2 ≤ α*x := ready.2.1
  have logle : 4*(a+b)*log ((n:ℝ)+1) ≤ α*x :=
    ready.2.2.1.trans (Nat.floor_le (mul_nonneg ap.le xp))
  refine ⟨L,by unfold L; positivity,?_,?_,?_,?_⟩
  · unfold L
    rw [← rpow_mul_natCast hp.le]
    norm_num
  · exact logle.trans ((le_mul_of_one_le_left (mul_nonneg ap.le xp) (by linarith : 1 ≤ 4+τ)).trans top)
  · apply lt_of_lt_of_le _ top
    linarith only [bottom,mul_le_mul_of_nonneg_left hd (show 0 ≤ 2+τ by positivity)]
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₀ hr.le)
    linarith only [bottom,mul_le_mul_of_nonneg_left hd (show 0 ≤ τ+10 by positivity),
      mul_le_mul_of_nonneg_right av xp,mul_le_mul_of_nonneg_left le (sq_nonneg ρ)]

theorem loss_scale {β δ r : ℝ} (hb : 0 < β) (hd : 0 < δ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ 2*m → ∀ d : ℝ, log ((n:ℝ)+1) ≤ d →
      1 ≤ r*m ∧ -log r ≤ β*d ∧ 4 ≤ δ*d := by
  have g : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/r)),
    g.eventually (eventually_ge_atTop (-log r/β)),
    g.eventually (eventually_ge_atTop (4/δ))] with n hn s u v
  intro m hm d hl
  have h : log (n:ℝ) ≤ d := (log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans hl
  have mn : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
  refine ⟨?_,(div_le_iff₀' hb).mp (u.trans h),(div_le_iff₀' hd).mp (v.trans h)⟩
  linarith only [(div_le_iff₀' hr).mp s,mul_le_mul_of_nonneg_left mn hr.le]

end SpinLattice
