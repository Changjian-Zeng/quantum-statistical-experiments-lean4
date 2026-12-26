import FoldedIntersection

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
variable {d n : ℕ} {A B J : Mat (Fin d)}

theorem real_columns {U : Mat (Fin d)} (hU : Uᴴ * U = 1) (ha : A.PosSemidef)
    {z : Fin d → ℂ} (he : A * U = U * diagonal z) :
    A * U = U * diagonal (fun k => ((z k).re : ℂ)) := by
  have p := ha.conjTranspose_mul_mul_same U
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hU,Matrix.one_mul] at p
  have t (i : Fin d) : 0 ≤ z i := by simpa only [diagonal_apply_eq] using p.diag_nonneg (i := i)
  have e : (fun k => ((z k).re : ℂ)) = z := by
    funext i
    exact Complex.ext rfl (Complex.nonneg_iff.mp (t i)).2
  rwa [e]

theorem joint_slots (ha : A.PosSemidef) (hb : B.PosSemidef) (hj : J.IsHermitian)
    (h : Commute A B) (ga : Commute J A) (gb : Commute J B) :
    ∃ (U : Mat (Fin d)) (a b : Fin d → ℝ) (z : Fin d → ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A * U = U * diagonal (fun k => (a k : ℂ)) ∧
      B * U = U * diagonal (fun k => (b k : ℂ)) ∧ J * U = U * diagonal z := by
  let X : Fin 3 → Mat (Fin d) := ![A,B,J]
  have sym (i) : (X i).IsHermitian := by
    fin_cases i
    · exact ha.isHermitian
    · exact hb.isHermitian
    · exact hj
  have comm (i j) : Commute (X i) (X j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact h | exact h.symm | exact ga | exact gb |
        exact ga.symm | exact gb.symm
  obtain ⟨U,hl,hr,g⟩ := joint_unitary sym comm
  obtain ⟨x,hx⟩ := g 0
  obtain ⟨y,hy⟩ := g 1
  obtain ⟨z,hz⟩ := g 2
  exact ⟨U,fun i => (x i).re,fun i => (y i).re,z,hl,hr,
    real_columns hl ha hx,real_columns hl hb hy,hz⟩

theorem slot_projection {U : Mat (Fin d)} (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
    (hj : J * J = J) {z : Fin d → ℂ} (hz : J * U = U * diagonal z) :
    let K := {i // z i = 1}
    let f := (Fintype.equivFin K).symm
    let V := U.submatrix id (fun k => (f k).val)
    Vᴴ * V = 1 ∧ V * Vᴴ = J := by
  intro K f V
  have one (i : Fin d) (hi : z i ≠ 1) : z i = 0 := by
    have e : diagonal z * diagonal z = diagonal z := by
      calc
        _ = Uᴴ * (U * diagonal z * diagonal z) := by
          rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.one_mul]
        _ = _ := by rw [← hz,Matrix.mul_assoc,← hz,← Matrix.mul_assoc J J,hj,hz,
          ← Matrix.mul_assoc,hl,Matrix.one_mul]
    have a := congrArg (fun T : Mat (Fin d) => T i i) e
    simp only [diagonal_mul,diagonal_apply_eq] at a
    exact (mul_eq_zero.mp (show z i * (z i - 1) = 0 by rw [mul_sub,a,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr hi)
  constructor
  · ext i j
    have e := congrArg (fun T : Mat (Fin d) => T (f i).val (f j).val) hl
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,Subtype.val_inj,
      Equiv.apply_eq_iff_eq] at e
    simpa only [V,Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,submatrix_apply,id] using e
  have eq : J = U * diagonal z * Uᴴ := by rw [← hz,Matrix.mul_assoc,hr,Matrix.mul_one]
  rw [eq]
  ext i j
  let v := fun k => U i k * star (U j k)
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [V,submatrix_apply,id,conjTranspose_apply,Matrix.mul_diagonal]
  change (∑ k, v (f k).val) = _
  rw [Equiv.sum_comp f (fun k : K => v k.val),subset_sum (fun k => z k = 1) v]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : z k = 1
  · simp [e,v]
  simp [one k e]

end MultipleDecisions
