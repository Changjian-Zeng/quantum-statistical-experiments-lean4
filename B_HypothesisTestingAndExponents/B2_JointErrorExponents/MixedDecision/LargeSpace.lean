import JointFrame
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

def High (A : Mat H) (V : Matrix H J ℂ) (w q : ℝ) : Prop :=
  ∃ k : ℕ, ∃ B : Matrix H (Fin k) ℂ, ∃ D : Matrix (Fin k) J ℂ, ∃ e : Fin k → ℝ,
    V = B * D ∧ A * B = B * diagonal (fun i => (e i : ℂ)) ∧
    ∀ i, q ≤ w * (Fintype.card J : ℝ) * e i

omit [DecidableEq J] in
theorem active_row {A U : Mat H} {V : Matrix H J ℂ} {a : H → ℝ} {w q : ℝ}
    (h : High A V w q) (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
    (hd : A * U = U * diagonal (fun i => (a i : ℂ)))
    (x : H) (j : J) (hne : (Uᴴ * V) x j ≠ 0) :
    q ≤ w * (Fintype.card J : ℝ) * a x := by
  obtain ⟨k,B,D,e,hv,he,hw⟩ := h
  rw [hv,← Matrix.mul_assoc,Matrix.mul_apply] at hne
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have v := left_ne_zero_of_mul hi
  have drop : Uᴴ * A = diagonal (fun i => (a i : ℂ)) * Uᴴ := by
    calc
      _ = Uᴴ * (A * U) * Uᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one]
      _ = _ := by rw [hd,← Matrix.mul_assoc,hl,Matrix.one_mul]
  have m : diagonal (fun i => (a i : ℂ)) * (Uᴴ * B) =
      Uᴴ * B * diagonal (fun i => (e i : ℂ)) := by
    rw [← Matrix.mul_assoc,← drop,Matrix.mul_assoc,he,Matrix.mul_assoc]
  have t := congrArg (fun M => M x i) m
  simp only [diagonal_mul,mul_diagonal] at t
  rw [mul_comm _ (e i : ℂ)] at t
  rw [Complex.ofReal_injective (mul_right_cancel₀ v t)]
  exact hw i

theorem projection_mass {W : Matrix H J ℂ} (hu : Wᴴ * W = 1) :
    let y := fun x => ((W * Wᴴ) x x).re
    (∀ x, 0 ≤ y x ∧ y x ≤ 1) ∧ ∑ x, y x = Fintype.card J := by
  dsimp only
  constructor
  · intro x
    refine ⟨(Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose W).diag_nonneg).1,?_⟩
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - W * Wᴴ)
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,Matrix.mul_assoc W Wᴴ W,hu,Matrix.mul_one,sub_self,sub_zero] at h
    have t := (Complex.nonneg_iff.mp (h.diag_nonneg (i := x))).1
    simpa [sub_nonneg] using t
  · have h := congrArg Complex.re (trace_mul_comm W Wᴴ)
    rw [hu,trace_one] at h
    simpa [trace,Complex.re_sum] using h

end MultipleDecisions
