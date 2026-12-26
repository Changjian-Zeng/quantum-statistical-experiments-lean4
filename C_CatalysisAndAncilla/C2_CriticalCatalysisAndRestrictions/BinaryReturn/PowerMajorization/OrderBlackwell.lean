import PowerMajorization.OrderTests

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Law.nonempty (p : Law ι) : Nonempty ι := by
  by_contra! h
  have e := p.total
  simp at e

theorem posterior_line {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a b : ℝ) :
    (p+q) * (a + (b-a)*posterior p q) = a*p + b*q := by
  rw [mul_add,mul_left_comm _ (b-a),posterior_mass hp hq]
  ring

theorem blackwell_sufficient (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ)
    (h : ∀ t : ℝ, overlap (law Y) t ≤ overlap (law X) t) : Converts Y X := by
  let _ : Nonempty κ := X.p.nonempty
  apply decision_sufficient
  intro a b
  let l (z : ℝ) (j : κ) := a j + (b j - a j)*z
  have ex (z : ℝ) : ∃ i, ∀ j, l z j ≤ l z i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (l z) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose k hk using ex
  let f (z : ℝ) := l z (k z)
  let m (z : ℝ) := b (k z) - a (k z)
  have hs (x y : ℝ) : f x + m x * (y-x) ≤ f y := by
    refine le_trans (b := l y (k x)) ?_ (hk y (k x))
    unfold f m l
    exact le_of_eq (by ring)
  let g i := k (posterior (Y.p i) (Y.q i))
  refine ⟨g,le_trans ?_ ((test_mono Y X h f m hs).trans_eq ?_)⟩
  · apply Finset.sum_le_sum
    intro j _
    rw [← posterior_line (X.p.nonneg j) (X.q.nonneg j)]
    exact mul_le_mul_of_nonneg_left (hk _ j) (add_nonneg (X.p.nonneg j) (X.q.nonneg j))
  · exact Finset.sum_congr rfl fun i _ => posterior_line (Y.p.nonneg i) (Y.q.nonneg i)
      (a (g i)) (b (g i))

theorem overlap_mono {Y : BinaryClassicalExp ι} {X : BinaryClassicalExp κ}
    (h : Converts Y X) (t : ℝ) : overlap (law Y) t ≤ overlap (law X) t := by
  obtain ⟨K,hp,hq⟩ := h
  rw [overlap_law,overlap_law]
  have e (i : ι) : min (exp t * Y.p i) (Y.q i) =
      ∑ j, min (exp t * Y.p i) (Y.q i) * K.entry i j := by rw [← Finset.mul_sum,K.rows,mul_one]
  conv_lhs => arg 2; ext i; rw [e i]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← hp j,← hq j,Finset.mul_sum]
  apply le_min
  · exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (K.nonneg i j)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (min_le_right _ _) (K.nonneg i j)

theorem blackwell (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ) :
    Converts Y X ↔ ∀ t : ℝ, overlap (law Y) t ≤ overlap (law X) t :=
  ⟨overlap_mono,blackwell_sufficient Y X⟩

end PowerMajorization
