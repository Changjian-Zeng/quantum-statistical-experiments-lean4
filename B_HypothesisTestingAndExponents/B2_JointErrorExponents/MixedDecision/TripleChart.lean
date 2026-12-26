import JointFrame
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H]
variable {X : Fin 3 → Mat H} {p : Fin 3 → H → ℝ} {U : Mat H}

structure Chart (X : Fin 3 → Mat H) (p : Fin 3 → H → ℝ) (U : Mat H) : Prop where
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  diag : ∀ i, X i * U = U * states p i
  positive : ∀ i x, 0 < p i x
  total : ∀ i, ∑ x, p i x = 1
  distinct : Function.Injective p

theorem chart_exists (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ p U, Chart X p U := by
  obtain ⟨V,hl,hr,g⟩ := joint_unitary (fun i => (hf i).1.isHermitian) hc
  choose v hv using g
  have he (i) : Vᴴ * X i * V = diagonal (v i) := by
    rw [Matrix.mul_assoc,hv,← Matrix.mul_assoc,hl,Matrix.one_mul]
  have hu : IsUnit V := ⟨⟨V,Vᴴ,hr,hl⟩,rfl⟩
  have hpos (i x) : 0 < v i x := by
    have h := (hf i).1.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
    rw [he] at h
    simpa using (h.diag_pos (i := x))
  let q := fun i x => (v i x).re
  have eq (i x) : (q i x : ℂ) = v i x := by
    exact Complex.ext rfl (Complex.pos_iff.mp (hpos i x)).2
  have form (i) : states q i = diagonal (v i) := by simp [states,eq]
  refine ⟨q,V,hl,hr,fun i => (hv i).trans (by rw [form]),
    fun i x => (Complex.pos_iff.mp (hpos i x)).1,?_,?_⟩
  · intro i
    have h := congrArg Matrix.trace (he i)
    rw [trace_mul_cycle, hr, Matrix.one_mul, (hf i).2, trace_diagonal] at h
    exact_mod_cast (show (↑(∑ x, q i x) : ℂ) = 1 by rw [Complex.ofReal_sum]; simp_rw [eq]; exact h.symm)
  · intro i j e
    apply hd
    have z (a) : X a = V * states q a * Vᴴ := by
      rw [form,← hv,Matrix.mul_assoc,hr,Matrix.mul_one]
    rw [z i,z j]
    simp [states,e]

theorem power_chart (c : Chart X p U) (n : ℕ) :
    let W := tensorPowerMat U n
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ i, copies X n i * W = W * states (words p n) i := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,c.left,tensorPowerMat_one]
  · rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,c.right,tensorPowerMat_one]
  · intro i
    rw [← words_eq,copies,copies,tensorPowerMat_mul,tensorPowerMat_mul,c.diag]

end MultipleDecisions
