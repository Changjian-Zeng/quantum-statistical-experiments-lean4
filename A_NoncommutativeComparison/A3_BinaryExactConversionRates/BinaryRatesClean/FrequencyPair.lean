import BothConclusion

noncomputable section
namespace SlopeForms
open CongruentForms TargetForms
set_option maxHeartbeats 1200000

variable {L : Type} [Fintype L] {c : L → ℝ}

def pairMass (p : Pairs L → ℝ) (i : L) : ℝ :=
  (∑ j, p (some i, j)) + ∑ j, p (j, some i)

def pairOrder (w : L → ℝ) (p : Pairs L → ℝ) : ℝ :=
  (∑ l, w l * pairMass p l)⁻¹

theorem pair_order {w : L → ℝ} (h : PosDegree w c) (j : JointIndex c) :
    (∀ l, 0 < pairMass j.w l) ∧ pairOrder w j.w = (∑ i, c i) / (2 * j.θ) := by
  obtain ⟨hd,_,_,e⟩ := pos_degree_parts h
  have m (i : L) : pairMass j.w i = 2 * j.θ * degreePart c i :=
    (j.law.2.2 (some i)).trans (mul_assoc _ _ _).symm
  constructor
  · intro l
    rw [m]
    exact mul_pos (mul_pos two_pos j.ht) (div_pos (h.2.1 l) hd)
  have v : (∑ i, w i * pairMass j.w i) = (2 * j.θ) * ∑ i, w i * degreePart c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [m,mul_left_comm]
  rw [pairOrder,v,← e,mul_inv_rev,inv_inv,div_eq_mul_inv]

theorem pair_index [Nonempty L] {w : L → ℝ} {p : Pairs L → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hm : ∀ i, 0 < pairMass p i) :
    ∃ c : L → ℝ, PosDegree w c ∧ ∃ j : JointIndex c, j.w = p := by
  let A := ∑ i, pairMass p i
  let d := ∑ i, w i * pairMass p i
  let c : L → ℝ := fun i => pairMass p i / d
  have ha : 0 < A := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hd : 0 < d := Finset.sum_pos (fun i _ => mul_pos (hw i) (hm i)) Finset.univ_nonempty
  have hc : PosDegree w c := by
    refine ⟨hw,fun i => div_pos (hm i) hd,?_⟩
    simp only [c,← mul_div_assoc,← Finset.sum_div]
    exact div_self hd.ne'
  have sum : (∑ i, c i) = A / d := by
    unfold c A
    rw [Finset.sum_div]
  have total : ((∑ j, p (none,j)) + ∑ j, p (j,none)) + A = 2 := by
    have l := hs
    have r := hs
    rw [Fintype.sum_prod_type,Fintype.sum_option] at l
    rw [Fintype.sum_prod_type_right,Fintype.sum_option] at r
    unfold A pairMass
    rw [Finset.sum_add_distrib]
    linarith
  have nonneg : 0 ≤ (∑ j, p (none,j)) + ∑ j, p (j,none) :=
    add_nonneg (Finset.sum_nonneg fun j _ => hp _) (Finset.sum_nonneg fun j _ => hp _)
  have law : Matching (enlarged (A / 2) c) p := by
    refine ⟨hp,hs,?_⟩
    rintro (_|i)
    · rw [enlarged]
      linarith
    · change pairMass p i = 2 * (A / 2 * degreePart c i)
      rw [degreePart,sum]
      change pairMass p i = 2 * (A / 2 * (pairMass p i / d / (A / d)))
      field_simp
  exact ⟨c,hc,⟨A / 2,half_pos ha,by linarith,p,law⟩,rfl⟩

end SlopeForms
#print axioms SlopeForms.pairMass
#print axioms SlopeForms.pairOrder
#print axioms SlopeForms.pair_order
#print axioms SlopeForms.pair_index