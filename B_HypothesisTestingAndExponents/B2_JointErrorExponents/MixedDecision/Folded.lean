import TripleChart
import LargeSpace
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

theorem mass_bound [Nonempty J] {W : Matrix H J ℂ} (hu : Wᴴ * W = 1)
    {f : H → ℝ} (hf : ∀ x, 0 ≤ f x) (q : ℝ)
    (h : ∀ x j, W x j ≠ 0 → q ≤ (Fintype.card J : ℝ) * f x) :
    q ≤ ∑ x, f x := by
  let y := fun x => ((W * Wᴴ) x x).re
  obtain ⟨b,s⟩ := projection_mass hu
  have key (x) : y x * q ≤ (Fintype.card J : ℝ) * f x := by
    by_cases hn : ∃ j, W x j ≠ 0
    · obtain ⟨j,hj⟩ := hn
      exact (mul_le_mul_of_nonneg_left (h x j hj) (b x).1).trans
        (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (hf x)) (b x).2)
    push Not at hn
    have z : y x = 0 := by simp [y,Matrix.mul_apply,hn]
    rw [z,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hf x)
  have t := Finset.sum_le_sum (s := Finset.univ) fun x _ => key x
  rw [← Finset.sum_mul,← Finset.mul_sum,s] at t
  exact le_of_mul_le_mul_left t (by exact_mod_cast Fintype.card_pos)

def firstEdge : Edge (Fin 3) := ⟨(0,1),by decide⟩

theorem high_bound [Nonempty J] {X : Fin 3 → Mat H} {p : Fin 3 → H → ℝ} {U : Mat H}
    (c : Chart X p U) {n : ℕ} {V : Matrix (Fin n → H) J ℂ}
    (hi : Vᴴ * V = 1) {w : Fin 3 → ℝ} {M q : ℝ} (hm : 0 ≤ M) (hw : ∀ i, w i ≤ M)
    (h : ∀ i, High (copies X n i) V (w i) q) {r : ℝ} (gap : overlapGap p r) :
    q ≤ M * exp (-r*n) := by
  obtain ⟨hl,hr,hd⟩ := power_chart c n
  let T := tensorPowerMat U n
  have iso : (Tᴴ * V)ᴴ * (Tᴴ * V) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc T,
      hr,Matrix.one_mul,hi]
  have ht := triple_power c.positive gap n firstEdge 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hm)
  rw [Finset.mul_sum]
  have nn := (words_table (p := p) ⟨fun i x => (c.positive i x).le,c.total⟩ n).1
  refine mass_bound iso (fun x => mul_nonneg hm ?_) q ?_
  · simp only [commonPart,firstEdge,show ¬ ((2:Fin 3) = 0 ∨ (2:Fin 3) = 1) by decide,ite_false]
    exact le_min (le_min (nn _ _) (nn _ _)) (nn _ _)
  intro x j e
  have b (i) : q ≤ (Fintype.card J : ℝ) * M * words p n i x := by
    rw [mul_comm _ M]
    exact (active_row (h i) hl hr (hd i) x j e).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg _)) (nn i x))
  have d : 0 ≤ (Fintype.card J : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hm
  simp only [commonPart,firstEdge,show ¬ ((2:Fin 3) = 0 ∨ (2:Fin 3) = 1) by decide,ite_false,
    ← mul_assoc,mul_min_of_nonneg _ _ d]
  exact le_min (le_min (b _) (b _)) (b _)

end MultipleDecisions
