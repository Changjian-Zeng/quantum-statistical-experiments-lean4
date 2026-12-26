import QuantumSynergy.FrameData

/-! One rational elimination step. Positivity of the smaller matrix is
proved by evaluating the original form on a vector whose leading
coordinate cancels the first row. -/
noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis Matrix

namespace Elimination

variable {n : ℕ} (G : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)

def row (j : Fin (n+1)) : ℂ := G 0 j / G 0 0

def remaining : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => G i.succ j.succ - star (row G i.succ) * G 0 0 * row G j.succ

theorem pivot_pos (hp : IsPD G) : 0 < (G 0 0).re := by
  have ne : (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1) → ℂ) ≠ 0 := by
    intro eq
    have e := congrFun eq 0
    simp at e
  have h := hp.2 _ ne
  rwa [vecQuad_stdBasis] at h

private theorem pivot_ne (hp : IsPD G) : G 0 0 ≠ 0 := by
  intro e
  have h := pivot_pos G hp
  rw [e, Complex.zero_re] at h
  exact h.false

theorem row_zero (hp : IsPD G) : row G 0 = 1 :=
  div_self (pivot_ne G hp)

theorem row_entry (hp : IsPD G) (j : Fin (n+1)) :
    G 0 0 * row G j = G 0 j :=
  mul_div_cancel₀ _ (pivot_ne G hp)

private theorem flip (hp : IsPD G) (i j : Fin (n+1)) : star (G i j) = G j i :=
  congrFun (congrFun hp.1.eq j) i

theorem col_entry (hp : IsPD G) (i : Fin (n+1)) :
    star (row G i) * G 0 0 = G i 0 := by
  have e := congrArg star (row_entry G hp i)
  rwa [star_mul, flip G hp, flip G hp] at e

theorem rat_row (hr : RatMat G) (j : Fin (n+1)) : ∃ r : ℚ, row G j = (r : ℂ) := by
  obtain ⟨a,ha⟩ := hr 0 j
  obtain ⟨b,hb⟩ := hr 0 0
  exact ⟨a/b, by rw [row, ha, hb]; push_cast; rfl⟩

theorem rat_remaining (hp : IsPD G) (hr : RatMat G) : RatMat (remaining G) := by
  intro i j
  obtain ⟨a,ha⟩ := hr i.succ j.succ
  obtain ⟨b,hb⟩ := hr i.succ 0
  obtain ⟨c,hc⟩ := rat_row G hr j.succ
  refine ⟨a - b*c, ?_⟩
  rw [remaining, Matrix.of_apply, col_entry G hp, ha, hb, hc]
  push_cast
  rfl

theorem remaining_pos (hp : IsPD G) : IsPD (remaining G) := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, remaining, Matrix.of_apply, star_sub,
      star_mul, star_star, flip G hp]
    ring
  intro z nz
  let v : Fin (n+1) → ℂ := Fin.cons (-(∑ j, row G j.succ * z j)) z
  have tail (i : Fin n) : v i.succ = z i := Fin.cons_succ _ _ _
  have vn : v ≠ 0 := by
    intro e
    apply nz
    funext i
    rw [← tail i, e]
    rfl
  have head : (G *ᵥ v) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_succ, Fin.cons_zero,
      mul_neg, Finset.mul_sum, ← mul_assoc, row_entry G hp, neg_add_cancel]
  have rest (i : Fin n) : (G *ᵥ v) i.succ = (remaining G *ᵥ z) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_succ, Fin.cons_zero,
      remaining, Matrix.of_apply, col_entry G hp, sub_mul, mul_neg, Finset.mul_sum,
      Finset.sum_sub_distrib, mul_assoc]
    ring
  have eq : vecQuad G v = vecQuad (remaining G) z := by
    unfold vecQuad dotProduct
    rw [Fin.sum_univ_succ, head, mul_zero, zero_add]
    simp only [Pi.star_apply, tail, rest]
  rw [← eq]
  exact hp.2 v vn

end Elimination
end QuantumSynergy
