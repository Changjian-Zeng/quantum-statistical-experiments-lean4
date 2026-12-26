import QuantumCommon.TaskConclusion
import QuantumErasure.Readout

/-! Exact diagonal outputs from a common finite instrument with task-dependent channels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {T F : Type} {Z : T → Type} [Fintype F] [DecidableEq F]
    [∀ t, Fintype (Z t)] [∀ t, DecidableEq (Z t)]

/-- Both inputs use the same instrument and the same decoding channels. -/
def channelRecord (P Q : Matrix F F ℂ) (d : ℕ) (X Y : (t : T) → Z t → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → CPMap F (Fin d)),
    (∑ j, (A j).krausSum = 1) ∧
    ∀ t, ∃ D : J → CPTPMap (Fin d) (Z t),
      (∑ j, (D j).apply ((A j).apply P)) = diagonal (fun i => (X t i : ℂ)) ∧
      (∑ j, (D j).apply ((A j).apply Q)) = diagonal (fun i => (Y t i : ℂ))

variable {P Q : Matrix F F ℂ} {d : ℕ} {X Y : (t : T) → Z t → ℝ}

theorem channel_to_cp (h : channelRecord P Q d X Y) : cpTaskRecord P Q d X Y := by
  obtain ⟨J,inst,A,ha,hd⟩ := h
  refine ⟨J,inst,A,ha,?_⟩
  intro t
  obtain ⟨D,hP,hQ⟩ := hd t
  choose M hm hs he using fun j => QuantumErasure.effects_of_channel (D j)
  have hw (R : Matrix F F ℂ) (x : Z t → ℝ)
      (h : (∑ j, (D j).apply ((A j).apply R)) = diagonal (fun i => (x i : ℂ))) :
      (fun i => ∑ j, testRow (M j) ((A j).apply R) i) = x := by
    funext i
    have hi := congrArg (fun B : Matrix (Z t) (Z t) ℂ => (B i i).re) h
    simpa only [testRow, he, Matrix.sum_apply, Complex.re_sum, diagonal_apply_eq,
      Complex.ofReal_re] using hi
  exact ⟨M,hm,hs,hw P _ hP, hw Q _ hQ⟩

/-- Positivity ensures the traces used by the readout rule are real. -/
theorem channel_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    channelRecord P Q d X Y ↔ cpTaskRecord P Q d X Y := by
  refine ⟨channel_to_cp, ?_⟩
  rintro ⟨J,inst,A,ha,hm⟩
  refine ⟨J,inst,A,ha,?_⟩
  intro t
  obtain ⟨M,he,hs,hP,hQ⟩ := hm t
  choose D hd using fun j => QuantumErasure.channel_of_effects (M j) (he j) (hs j)
  have hw (R : Matrix F F ℂ) (x : Z t → ℝ) (hr : R.PosSemidef)
      (h : (fun i => ∑ j, testRow (M j) ((A j).apply R) i) = x) :
      (∑ j, (D j).apply ((A j).apply R)) = diagonal (fun i => (x i : ℂ)) := by
    have ht (j : J) (i : Z t) : (M j i * (A j).apply R).trace =
        (testRow (M j) ((A j).apply R) i : ℂ) :=
      Complex.ext rfl (Complex.le_def.mp
        (positive_trace_product (he j i) ((A j).apply_posSemidef hr)).1).2.symm
    ext i k
    by_cases hik : i = k
    · subst k
      simp only [Matrix.sum_apply, hd, diagonal_apply_eq, ht, ← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (congrFun h i)
    · simp [Matrix.sum_apply, hd, hik]
  exact ⟨D,hw P _ hp hP,hw Q _ hq hQ⟩

end QuantumCommon
