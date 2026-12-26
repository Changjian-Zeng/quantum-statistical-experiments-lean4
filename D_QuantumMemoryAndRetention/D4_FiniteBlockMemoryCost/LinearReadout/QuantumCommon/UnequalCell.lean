import QuantumCommon.UnequalBranch
import QuantumCommon.PairEnergy
import QuantumCommon.RiskMeasured

/-! The two ordered side terms suffice for separately scaled columns. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I : Type} [Fintype F] [Fintype I] {d : ℕ} {s t : ℝ} {c : ℂ}

private theorem unequal_three {a b c e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : b ≤ e ∨ c ≤ a) :
    min (a+b) (c+e) ≤ min a e + (min a c + min b e) := by
  rcases le_total a e with H | H
  · rw [min_eq_left H]
    rcases le_total b e with K | K
    · rw [min_eq_left K]
      linarith only [min_le_left (a+b) (c+e), le_min ha hc]
    rw [min_eq_right K]
    rcases h with h | h
    · linarith only [h, min_le_left (a+b) (c+e), le_min ha hc]
    rw [min_eq_right h]
    linarith only [ha, min_le_right (a+b) (c+e)]
  rw [min_eq_right H]
  rcases le_total c a with K | K
  · rw [min_eq_right K]
    linarith only [min_le_right (a+b) (c+e), le_min hb he]
  rw [min_eq_left K]
  rcases h with h | h
  · rw [min_eq_left h]
    linarith only [he, min_le_left (a+b) (c+e)]
  linarith only [h, min_le_right (a+b) (c+e), le_min hb he]

private theorem unequal_scalar {X Y v w : I → ℝ} {p q p' q' u : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p') (hq' : 0 ≤ q')
    (hP : p' ≤ p) (hQ : q' ≤ q) (hu : 0 ≤ u)
    (hv : ∀ l, 0 ≤ v l) (hw : ∀ l, 0 ≤ w l)
    (hv1 : ∑ l, v l = 1) (hw1 : ∑ l, w l = 1)
    (hx : ∀ l, X l ≤ 2 * (p * (s * v l) + p' * (t * w l)))
    (hy : ∀ l, Y l ≤ 2 * (q' * (s * v l) + q * (t * w l))) :
    readoutRisk X Y u ≤
      2 * readoutRisk (fun l => p * (s * v l)) (fun l => q * (t * w l)) u +
      2 * (s * min p (u*q') + t * min p' (u*q)) := by
  unfold readoutRisk
  calc
    _ ≤ ∑ l, 2 * (min (p * (s * v l)) (u * (q * (t * w l))) +
        (s * min p (u*q') * v l + t * min p' (u*q) * w l)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have V := mul_nonneg hs.le (hv l)
      have W := mul_nonneg ht.le (hw l)
      have h := min_le_min (hx l) (mul_le_mul_of_nonneg_left (hy l) hu)
      rw [mul_left_comm u 2, mul_add u, ← mul_assoc u, ← mul_assoc u,
        ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)] at h
      have h' : p' * (t * w l) ≤ u*q * (t * w l) ∨ u*q' * (s * v l) ≤ p * (s * v l) := by
        rcases le_total p (u*q) with hh | hh
        · exact .inl (mul_le_mul_of_nonneg_right (hP.trans hh) W)
        exact .inr (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hQ hu).trans hh) V)
      refine h.trans (mul_le_mul_of_nonneg_left ((unequal_three
        (mul_nonneg hp V) (mul_nonneg hp' W) (mul_nonneg (mul_nonneg hu hq') V)
        (mul_nonneg (mul_nonneg hu hq) W) h').trans_eq ?_) (by norm_num))
      have h₁ : min (p * (s * v l)) (u*q' * (s * v l)) = s * min p (u*q') * v l := by
        rw [mul_comm p (s * v l), mul_comm (u*q') (s * v l), ← mul_min_of_nonneg _ _ V]
        ring
      have h₂ : min (p' * (t * w l)) (u*q * (t * w l)) = t * min p' (u*q) * w l := by
        rw [mul_comm p' (t * w l), mul_comm (u*q) (t * w l), ← mul_min_of_nonneg _ _ W]
        ring
      rw [h₁, h₂, mul_assoc u q]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hv1, hw1]
      ring

private theorem unequal_energy (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (a : F → ℂ) {P : ℝ} (hs : 0 < s) (h : prefixEnergy x p a ≤ P) :
    prefixEnergy x p ((Real.sqrt s : ℂ) • a) ≤ P * s := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h hs.le)
  rw [prefixEnergy, prefixEnergy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_star,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hs.le]
  ring

theorem unequal_cell (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (a b : F → ℂ) (i j i' j' : Fin d) (V : Matrix I (Fin 2) ℂ)
    (hs : 0 < s) (ht : 0 < t) (hc : 4 * ‖c‖^2 ≤ s*t) (hV : Vᴴ * V = 1)
    (hp : ∀ l, 0 ≤ p l) (hq : ∀ l, 0 ≤ q l) (hp' : p i' ≤ p i) (hq' : q j' ≤ q j)
    (h₁ : prefixEnergy x p a ≤ p i) (h₂ : prefixEnergy x p b ≤ p i')
    (h₃ : prefixEnergy y q a ≤ q j') (h₄ : prefixEnergy y q b ≤ q j) :
    let U := V * pairColumn 1 (c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)))
    ∀ u, 0 ≤ u → readoutRisk (branchLaw x p (V * unequalBranch a b s t c))
      (branchLaw y q (V * unequalBranch a b s t c)) u ≤
      2 * readoutRisk (fun l => p i * (s * ‖U l 0‖^2))
        (fun l => q j * (t * ‖U l 1‖^2)) u +
      2 * (s * min (p i) (u * q j') + t * min (p i') (u * q j)) := by
  intro U u hu
  have hn := (pair_column zero_lt_one (unequal_scale hs ht hc)).1
  refine unequal_scalar (v := fun l => ‖U l 0‖^2) (w := fun l => ‖U l 1‖^2)
    hs ht (hp i) (hq j) (hp i') (hq j') hp' hq' hu (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (risk_norm hV hn 0) (risk_norm hV hn 1) ?_ ?_
  · intro l
    simpa only [unequalBranch, U, mul_one, mul_assoc] using
      pair_energy (c := c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)))
        _ _ x p V zero_le_one hp (unequal_energy _ _ _ hs h₁) (unequal_energy _ _ _ ht h₂) l
  · intro l
    simpa only [unequalBranch, U, mul_one, mul_assoc] using
      pair_energy (c := c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)))
        _ _ y q V zero_le_one hq (unequal_energy _ _ _ hs h₃) (unequal_energy _ _ _ ht h₄) l

end QuantumCommon
