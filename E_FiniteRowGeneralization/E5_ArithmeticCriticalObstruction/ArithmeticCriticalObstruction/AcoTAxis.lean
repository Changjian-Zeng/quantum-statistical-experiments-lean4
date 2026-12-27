import AcoTEntries
import AcoTPaths

namespace ArithmeticCriticalObstruction
open Set Filter Topology

open Polynomial

theorem raw_axis :
    ∃ R : Site → Polynomial ℝ, (∀ i, (R i).natDegree ≤ 1) ∧
      ∀ z : ℝ, ∀ i : Site, (R i).eval z = raw 2 z⁻¹ i := by
  let a (i : Site) := (if i.1.1 then (2:ℝ)⁻¹ else 1) * height i.2
  let R (i : Site) : Polynomial ℝ := C (a i) * (if i.1.2 then X else 1)
  refine ⟨R,?_,?_⟩
  · intro i
    refine natDegree_mul_le.trans ?_
    split <;> simp
  intro z i
  simp only [R,raw,horiz,a,inv_inv,eval_mul,eval_C]
  by_cases hi : i.1.2 = true
  · simp only [hi,ite_true,eval_X]
    ring
  simp [hi]

theorem axis_forms :
    ∃ (Q : Polynomial ℝ) (P : Bool → Bool → Site → Site → Polynomial ℝ),
      Q.natDegree ≤ 2 ∧ (∀ d r i j, (P d r i j).natDegree ≤ 2) ∧
      ∀ z : ℝ, 0 < z → 0 < Q.eval z ∧
        ∀ d r i j, (experiment 2 z⁻¹ d r) i j =
          (((P d r i j).eval z / Q.eval z : ℝ) : ℂ) := by
  obtain ⟨R,hr,he⟩ := raw_axis
  let Q := ∑ k, R k ^ 2
  let B (d : Bool) (i j : Site) := (basicFrac d i j : ℝ)
  let P (d r : Bool) (i j : Site) :=
    if r then C (8 * B d i j) * (R i * R j) else C (B d i j) * Q
  have hQ : Q.natDegree ≤ 2 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left 2 (hr i))
  have hB (d : Bool) (i j : Site) : (B d i j : ℂ) = (basic d) i j := by
    exact (Complex.ofReal_ratCast _).trans (basic_frac d i j)
  refine ⟨Q,P,hQ,?_,?_⟩
  · intro d r i j
    unfold P
    split
    · apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      exact natDegree_mul_le.trans (Nat.add_le_add (hr i) (hr j))
    apply natDegree_mul_le.trans
    rwa [natDegree_C,zero_add]
  intro z hz
  have hq : Q.eval z = normSq 2 z⁻¹ := by
    simp only [Q,eval_finsetSum,eval_pow,he,normSq]
  have hv := inv_pos.mpr hz
  have hpos : 0 < Q.eval z := hq.symm ▸ normSq_pos (by norm_num : (0:ℝ)<2) hv
  refine ⟨hpos,?_⟩
  intro d r i j
  cases r
  · change (basic d) i j = (((C (B d i j) * Q).eval z / Q.eval z : ℝ) : ℂ)
    rw [eval_mul,eval_C,mul_div_cancel_right₀ _ hpos.ne',hB]
  rw [entry_formula (by norm_num : (0:ℝ)<2) hv,← hB]
  simp only [P,ite_true,eval_mul,eval_C,he,hq]
  push_cast
  ring

theorem axis_rational_function (d r : Bool) (i j : Site) :
    ∃ P Q : Polynomial ℝ, P.natDegree ≤ 2 ∧ Q.natDegree ≤ 2 ∧
      ∀ z ∈ CurveBand, Q.eval z ≠ 0 ∧ (experiment 2 z⁻¹ d r) i j =
        ((P.eval z / Q.eval z : ℝ) : ℂ) := by
  obtain ⟨Q,P,hq,hp,h⟩ := axis_forms
  refine ⟨P d r i j,Q,hp d r i j,hq,?_⟩
  intro z hz
  have hpos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) hz.1
  exact ⟨(h z hpos).1.ne',(h z hpos).2 d r i j⟩

end ArithmeticCriticalObstruction

