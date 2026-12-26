import ScaleChoice

noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert Real Filter
open scoped MatrixOrder ComplexOrder

theorem iso_card {H F : Type} [Fintype H] [Fintype F] [DecidableEq F]
    {J : Matrix H F ℂ} (hj : Jᴴ*J = 1) : Fintype.card F ≤ Fintype.card H := by
  have k := (Matrix.rank_mul_le_right Jᴴ J).trans (Matrix.rank_le_card_height J)
  rwa [hj,Matrix.rank_one] at k

theorem support_scale {g : ℝ} (hg : 0 < g) (Lx Ly : ℝ) (p q : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x y u v : ℝ, 0 < u → 0 < v → u ≤ x → v ≤ y →
      x ≤ ((N:ℝ)+1)^p → y ≤ ((N:ℝ)+1)^q →
      max (N*Lx+log x) (N*Ly+log y) ≤ N*(max Lx Ly+1) ∧ log v + log (u*v)<g*N/4 := by
  filter_upwards [log_small (show (0:ℝ) < 4 by norm_num) p,
    log_small (show (0:ℝ) < 4 by norm_num) q,poly_loss hg q (p+q)] with N xp yq loss
  intro x y u v up vp ux vy xle yle
  constructor
  · apply max_le
    · have a := log_le_log (up.trans_le ux) xle
      rw [log_pow] at a
      linarith only [a,xp,mul_le_mul_of_nonneg_left (le_max_left Lx Ly) (Nat.cast_nonneg (α := ℝ) N)]
    · have a := log_le_log (vp.trans_le vy) yle
      rw [log_pow] at a
      linarith only [a,yq,mul_le_mul_of_nonneg_left (le_max_right Lx Ly) (Nat.cast_nonneg (α := ℝ) N)]
  · apply loss v (u*v) vp (mul_pos up vp) (vy.trans yle)
    rw [pow_add]
    exact mul_le_mul (ux.trans xle) (vy.trans yle) vp.le (by positivity)

end RegularBridge
#print axioms RegularBridge.iso_card
#print axioms RegularBridge.support_scale
