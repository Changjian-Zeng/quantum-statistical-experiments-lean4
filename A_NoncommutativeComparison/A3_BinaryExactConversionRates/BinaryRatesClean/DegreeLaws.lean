import OrdinaryLaw

noncomputable section
namespace CongruentForms
open SingleSign
set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] {w p c : L → ℝ}

def PosDegree (w c : L → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i, 0 < c i) ∧ ∑ i, w i * c i = 1

def degreePart (c : L → ℝ) (i : L) := c i / (∑ j, c j)

theorem pos_degree (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (h : PositiveWeights w p) : PosDegree w (posCoeff w p) := by
  refine ⟨h.1,fun i => div_pos (hp i) (h.1 i),?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (h.1 i).ne'

theorem degree_parts (hc : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i) :
    (∀ i, 0 ≤ degreePart c i) ∧ ∑ i, degreePart c i = 1 := by
  refine ⟨fun i => div_nonneg (hc i) hd.le,?_⟩
  unfold degreePart
  rw [← Finset.sum_div,div_self hd.ne']

theorem pos_degree_parts (h : PosDegree w c) :
    (0 < ∑ i, c i) ∧ (∀ i, 0 ≤ degreePart c i) ∧ (∑ i, degreePart c i = 1) ∧
    (∑ i, c i)⁻¹ = ∑ i, w i * degreePart c i := by
  obtain ⟨i,hi,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ j, w j * c j ≠ 0 by rw [h.2.2]; exact one_ne_zero)
  have h0 := fun j => (h.2.1 j).le
  have hd := Finset.sum_pos' (fun j _ => h0 j) ⟨i,hi,h.2.1 i⟩
  obtain ⟨hn,hs⟩ := degree_parts h0 hd
  refine ⟨hd,hn,hs,?_⟩
  simp only [degreePart,← mul_div_assoc,← Finset.sum_div,h.2.2,one_div]

variable [DecidableEq L] {b : L}

def NegDegree (b : L) (w c : L → ℝ) : Prop :=
  w b < 0 ∧ (∀ i, i ≠ b → 0 < w i) ∧ (∀ i, i ≠ b → 0 < c i) ∧ 0 ≤ c b ∧
    (-w b) * (∑ i, c i) + (∑ i ∈ Finset.univ.erase b, w i * c i) = 1

theorem negative_degree (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (h : NegativeWeights w p b) : NegDegree b w (negCoeff b w p) := by
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · intro i hi
    rw [negCoeff,ite_eq_right hi]
    exact div_pos (hp i) (h.2.1 i hi)
  · rw [negCoeff,ite_eq_left rfl]
    exact neg_nonneg.mpr h.2.2.1
  · have eq : (∑ i ∈ Finset.univ.erase b, w i * negCoeff b w p i) =
        ∑ i ∈ Finset.univ.erase b, p i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have ne := Finset.ne_of_mem_erase hi
      rw [negCoeff,ite_eq_right ne,mul_div_cancel₀ _ (h.2.1 i ne).ne']
    rw [neg_degree,mul_div_cancel₀ _ (neg_pos.mpr h.1).ne',eq,add_comm,
      Finset.sum_erase_add _ _ (Finset.mem_univ b),hsum]

theorem neg_degree_parts (h : NegDegree b w c) :
    (0 < ∑ i, c i) ∧ (∀ i, 0 ≤ degreePart c i) ∧ (∑ i, degreePart c i = 1) ∧
    (∑ i, c i)⁻¹ = -w b + (∑ i ∈ Finset.univ.erase b, w i * degreePart c i) ∧
    degreePart c b = 1 - ∑ i ∈ Finset.univ.erase b, degreePart c i := by
  obtain ⟨_,_,hp,hb,eq⟩ := h
  have hc (i : L) : 0 ≤ c i := by
    by_cases hi : i = b
    · rwa [hi]
    exact (hp i hi).le
  have hd : 0 < ∑ i, c i := by
    rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hc i)).eq_or_lt with hz|hz
    · have cz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc i)).mp hz.symm
      have c0 (i : L) := cz i (Finset.mem_univ i)
      simp [c0] at eq
    exact hz
  obtain ⟨hn,hs⟩ := degree_parts hc hd
  refine ⟨hd,hn,hs,?_,?_⟩
  · have e := congrArg (fun x : ℝ => x / (∑ i, c i)) eq
    rw [add_div,mul_div_cancel_right₀ _ hd.ne',one_div] at e
    simpa only [degreePart,← mul_div_assoc,← Finset.sum_div] using e.symm
  · rw [eq_sub_iff_add_eq,add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ b),hs]

end CongruentForms
#print axioms CongruentForms.PosDegree
#print axioms CongruentForms.degreePart
#print axioms CongruentForms.pos_degree
#print axioms CongruentForms.degree_parts
#print axioms CongruentForms.pos_degree_parts
#print axioms CongruentForms.NegDegree
#print axioms CongruentForms.negative_degree
#print axioms CongruentForms.neg_degree_parts