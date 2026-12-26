import QuantumCommon.TaskRecord
import QuantumCommon.RiskPad

/-! Padding an encoder and extending every task measurement. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {T F : Type} {Z : T → Type} [∀ t, Fintype (Z t)] [Fintype F] [DecidableEq F]
    {P Q : Matrix F F ℂ} {X Y : (t : T) → Z t → ℝ} {d n : ℕ}

private theorem risk_sum_nonempty {I G : Type} [Fintype I] [DecidableEq G] [Nonempty G]
    (A : I → Matrix G G ℂ) (h : ∑ i, A i = 1) : Nonempty I := by
  by_contra h0
  have : IsEmpty I := not_nonempty_iff.mp h0
  have he : (0 : Matrix G G ℂ) = 1 := by simpa only [Fintype.sum_empty] using h
  obtain ⟨g⟩ := ‹Nonempty G›
  have hz := congrArg (fun B : Matrix G G ℂ => B g g) he
  simp at hz

theorem task_nonempty (hp : IsQuantumState P) (hd : 0 < d) (h : taskRecord P Q d X Y) :
    ∀ t, Nonempty (Z t) := by
  have : Nonempty F := by
    by_contra h0
    have : IsEmpty F := not_nonempty_iff.mp h0
    have ht := hp.2
    simp [Matrix.trace] at ht
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨J,inst,A,ha,hm⟩ := h
  obtain ⟨j⟩ := risk_sum_nonempty (fun j => (A j)ᴴ * A j) ha
  intro t
  obtain ⟨M,_,hs,_⟩ := hm t
  exact risk_sum_nonempty (M j) (hs j)

theorem risk_record_mono (hd : 2 ≤ d) (h : taskRecord P Q 2 X Y) :
    taskRecord P Q d X Y := by
  obtain ⟨J,inst,A,ha,hm⟩ := h
  obtain ⟨V,hv,hp⟩ := risk_pad hd
  refine ⟨J,inst,fun j => V * A j,risk_pad_gram hv A ha,?_⟩
  intro t
  obtain ⟨M,hM,hs,hx,hy⟩ := hm t
  have hn (j : J) : Nonempty (Z t) := risk_sum_nonempty (M j) (hs j)
  have hl (j : J) : ∃ N : Z t → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧
      ∀ (R : Matrix (Fin 2) (Fin 2) ℂ) i, testRow N (V * R * Vᴴ) i = testRow (M j) R i := by
    have := hn j
    exact hp (Z t) (M j) (hM j) (hs j)
  choose N hN hr he using hl
  have ht (R : Matrix F F ℂ) : recordLaw (fun j => V * A j) R N = recordLaw A R M := by
    funext i
    unfold recordLaw
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using he j (A j * R * (A j)ᴴ) i
  exact ⟨N,hN,hr,(ht P).trans hx,(ht Q).trans hy⟩

theorem risk_copies_mono (hd : 2 ≤ d) (h : taskCopies P Q 2 X Y n) :
    taskCopies P Q d X Y n :=
  risk_record_mono (P := tensorPowerMat P n) (Q := tensorPowerMat Q n) hd h

end QuantumCommon


