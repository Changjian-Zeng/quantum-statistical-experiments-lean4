import DifferentialSupport

noncomputable section
namespace RowDifferential
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real RowMask RowTransform
open PositiveCharacters (Strict)
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {i : T} {D : RowCompare.System X → ℝ}

variable [Fintype T] {q : ℝ} {w : Weights T}

theorem Formula.lift (e : Formula i D q w) (h : Law i D) (Y : Table T) (hy : Y ∈ domain X) :
    D (RowCompare.lift X Y hy) = q * drift i w Y := by
  rw [RowCompare.lift,h.total,drift,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => e _

theorem Formula.support (e : Formula i D q w) (h : Law i D) (hq : 0 < q)
    {v : Letter X} (hi : v.x i ≠ 0) : ∀ j, w.w j ≠ 0 → v.x j ≠ 0 := by
  have r := e (probe v)
  rw [h.probe_zero hi,probe_on hi] at r
  apply probe_rigid
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp r.symm).resolve_left hq.ne')).resolve_left
    (by norm_num))).symm

theorem Formula.admitted (e : Formula i D q w) (h : Law i D) (hq : 0 < q)
    (hx : shared X) : admits i w X := by
  intro j hj a ha
  exact e.support h hq (v := atIndex (embed X (domain_origin hx)) a) ha j hj

theorem drift_character (hx : shared X) (i : T) (D : RowCompare.System X → ℝ)
    (sum : ∀ A B, D (A+B) = D A + D B)
    (mul : ∀ A B, D (A*B) = totalMass A i * D B + totalMass B i * D A)
    (mono : ∀ A B, reaches A B → D A ≤ D B)
    (weight_zero : ∀ (p : ℝ) (hp : 0 < p), D (state (weight X p hp)) = 0)
    (unit : D (lift X X (domain_origin hx)) = 1) :
    ∃ w : Weights T, admits i w X ∧ w.w i = 0 ∧ 0 < drift i w X ∧
      ∀ Y (hy : Y ∈ domain X), D (lift X Y hy) = drift i w Y / drift i w X := by
  have h : Law i D := ⟨sum,mul,mono,weight_zero⟩
  obtain ⟨q,w,hq,hz,e⟩ := h.normalized hx unit
  have t : q * drift i w X = 1 := (e.lift h X (domain_origin hx)).symm.trans unit
  have hp : 0 < drift i w X := pos_of_mul_pos_right (t.symm ▸ zero_lt_one) hq.le
  refine ⟨w,e.admitted h hq hx,hz,hp,fun Y hy => ?_⟩
  rw [e.lift h Y hy,eq_div_iff hp.ne',mul_right_comm,t,one_mul]

end RowDifferential

#print axioms RowDifferential.Law.entry_mul
#print axioms RowDifferential.Law.full
#print axioms RowDifferential.Law.sparse
#print axioms RowDifferential.Law.normalized
#print axioms RowDifferential.Formula.admitted
#print axioms RowDifferential.drift_character
