import RatioPanel
import Borders

noncomputable section
namespace RatioGrid
open RatioPanel RatioAverage GroupDifference

variable {D : Type} [Fintype D] {m n : ℕ} {μ : D → ℝ} {L : D → ℝ → ℝ → ℝ}
  {R : Fin m → Fin n → ℝ} {i : Fin m} {j : Fin n} {δ x y r a b c k : ℝ}

structure Vertices (μ : D → ℝ) (L : D → ℝ → ℝ → ℝ) (δ : ℝ)
    (R : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) : Prop where
  center : ∃ t, Vertex μ L δ 1 1 t (R i j)
  nextRow : i.val+1 < m → ∃ t, Vertex μ L δ 0 1 t (pad R (i.val+1) j)
  nextCol : j.val+1 < n → ∃ t, Vertex μ L δ 1 0 t (pad R i (j.val+1))
  diagonal : i.val+1 < m ∧ j.val+1 < n →
    ∃ t, Vertex μ L δ 0 0 t (pad R (i.val+1) (j.val+1))

theorem assured (h : ∃ t, Vertex μ L δ x y t r)
    (gap : ∀ l, 0 < μ l → k + 2*δ ≤ L l x y) : Vertex μ L δ x y k r := by
  obtain ⟨_, A, α, B, ha, ea, hb, eb, _, hr⟩ := h
  exact ⟨A, α, B, ha, ea, hb, eb, gap, hr⟩

theorem auxiliary_value (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (hd : 0 ≤ δ) (small : δ ≤ 1/4) {P : Prop} [Decidable P]
    (h : P → ∃ t, Vertex μ L δ x y t r) :
    |(if P then r else ratio μ L x y) - ratio μ L x y| ≤ 4*δ * ratio μ L x y := by
  split
  · rename_i hp
    obtain ⟨_,hv⟩ := h hp
    exact (exact_value hw mass small hv).2.2
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (ratio_pos hw (by rw [mass]; exact one_pos) L x y).le

theorem padded_corners (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (hd : 0 ≤ δ) (small : δ ≤ 1/4) (hb : 0 ≤ b) (step : b ≤ 1/4)
    (tx : 16*δ < a) (tz : 32*δ < c) {X Y Z : ℝ → ℝ → ℝ}
    (ctrl : RatioSquare.Control (ratio μ L) X Y Z a b c)
    (gap : ∀ l, 0 < μ l → k + 2*δ ≤ L l 1 1)
    (h : Vertices μ L δ R i j) :
    0 < R i j ∧ R i j ≤ Real.exp (-k) ∧ 0 < mixed R i j := by
  obtain ⟨p,q,e⟩ := exact_value hw mass small (assured h.center gap)
  obtain ⟨v,w,z⟩ := RatioSquare.corners ctrl (ε := 4*δ) (by positivity) hb step
    (by linarith only [tx]) (by linarith only [tz]) e
    (auxiliary_value hw mass hd small h.nextRow)
    (auxiliary_value hw mass hd small h.nextCol)
    (auxiliary_value hw mass hd small h.diagonal)
  refine ⟨p,q,?_⟩
  rw [mixed,pad_in]
  by_cases hi : i.val+1 < m
  · by_cases hj : j.val+1 < n
    · simpa only [ite_eq_left hi,ite_eq_left hj,ite_eq_left (And.intro hi hj)] using z
    · have je : j.val+1 = n := by omega
      rw [je,pad_column,pad_column,sub_zero,add_zero]
      exact sub_pos.mpr (by simpa only [ite_eq_left hi] using v)
  · have ie : i.val+1 = m := by omega
    rw [ie,pad_row,pad_row,sub_zero,add_zero]
    by_cases hj : j.val+1 < n
    · exact sub_pos.mpr (by simpa only [ite_eq_left hj] using w)
    · have je : j.val+1 = n := by omega
      rw [je,pad_column,sub_zero]
      exact p

end RatioGrid