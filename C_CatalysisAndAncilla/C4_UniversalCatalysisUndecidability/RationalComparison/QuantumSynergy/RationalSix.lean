import QuantumSynergy.FrameData

/-! Rational entries of the six-block Gram matrix and its label
projections. The argument takes place before any factorization. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

variable {s : ℕ}

private def LiftQ (x : ℝ) : Prop := ∃ t : ℚ, x = (t : ℝ)

private def EntriesQ {α β : Type} (A : Matrix α β ℝ) : Prop :=
  ∀ i j, LiftQ (A i j)

private theorem q_zero : LiftQ 0 := ⟨0, by norm_num⟩
private theorem q_one : LiftQ 1 := ⟨1, by norm_num⟩

private theorem q_identity {α : Type} [DecidableEq α] : EntriesQ (1 : Matrix α α ℝ) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> first | exact q_one | exact q_zero

private theorem q_scale {α β : Type} {A : Matrix α β ℝ} (h : EntriesQ A) :
    EntriesQ (gramScale • A) := by
  intro i j
  obtain ⟨r, e⟩ := h i j
  refine ⟨1 / 100 * r, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, e, gramScale]
  norm_num

private theorem q_slot (σ : Equiv.Perm (Fin s)) (g : Fin s → SOGroup 6 ℝ)
    (h : ∀ j, EntriesQ (g j).mat) : EntriesQ (slotOp σ g).mat := by
  change EntriesQ (slotOpMat σ g)
  rintro (⟨j,r,c⟩ | a) (⟨k,t,d⟩ | b)
  · change LiftQ (if k = σ.symm j ∧ c = d then (g j).mat r t else 0)
    split
    · exact h j r t
    · exact q_zero
  · exact q_zero
  · exact q_zero
  · change LiftQ (if a = b then 1 else 0)
    split
    · exact q_one
    · exact q_zero

private theorem q_step (g : Fin s → SOGroup 6 ℚ) (i j : Fin 6) :
    EntriesQ (internalStepOrth (fun k => SOGroup.ratToReal (g k)) i j).mat := by
  have shift : EntriesQ (slotShiftOrth s).mat :=
    q_slot _ _ (fun _ => q_identity)
  have mult : EntriesQ (slotMultOrth (fun k => SOGroup.ratToReal (g k))).mat :=
    q_slot _ _ (fun k u v => ⟨(g k).mat u v, rfl⟩)
  unfold internalStepOrth
  split_ifs
  · exact shift
  · exact fun a b => shift b a
  · exact mult
  · exact fun a b => mult b a
  · exact q_identity

private theorem q_left (s : ℕ) (x : SlotIdx s) : LiftQ (uVec s x) := by
  rcases x with ⟨j,r,c⟩ | a
  · simp only [uVec]
    split_ifs <;> first | exact q_one | exact q_zero
  · fin_cases a
    · exact ⟨3, by norm_num [uVec]⟩
    · exact q_zero

private theorem q_right (s : ℕ) (T : SOGroup 6 ℚ) (x : SlotIdx s) :
    LiftQ (vVec s (SOGroup.ratToReal T) x) := by
  rcases x with ⟨j,r,c⟩ | a
  · simp only [vVec]
    split
    · exact ⟨T.mat c r, rfl⟩
    · exact q_zero
  · fin_cases a
    · exact ⟨-2, by norm_num [vVec]⟩
    · exact ⟨3, by norm_num [vVec]⟩

set_option maxHeartbeats 800000 in
private theorem q_cross (g : Fin s → SOGroup 6 ℚ) (T : SOGroup 6 ℚ) (i j : Fin 6) :
    EntriesQ (crossGram (fun k => SOGroup.ratToReal (g k)) (SOGroup.ratToReal T) i j) := by
  have urow : EntriesQ (rowMat (uVec s)) := fun _ x => q_left s x
  have ucol : EntriesQ (colMat (uVec s)) := fun x _ => q_left s x
  have vrow : EntriesQ (rowMat (vVec s (SOGroup.ratToReal T))) := fun _ x => q_right s T x
  have vcol : EntriesQ (colMat (vVec s (SOGroup.ratToReal T))) := fun x _ => q_right s T x
  fin_cases i <;> fin_cases j <;> simp only [crossGram] <;>
    first
    | exact q_identity (α := Fin 1)
    | exact q_identity (α := SlotIdx s)
    | exact q_scale (q_identity (α := Fin 1))
    | exact q_scale urow
    | exact q_scale ucol
    | exact q_scale vrow
    | exact q_scale vcol
    | exact q_scale (q_step g _ _)

theorem rational_six (g : Fin s → SOGroup 6 ℚ) (T : SOGroup 6 ℚ) :
    RatMat ((sixBlockGramReal (fun j => SOGroup.ratToReal (g j))
      (SOGroup.ratToReal T)).map Complex.ofReal) := by
  intro i j
  let p := (sixBlockEquiv s).symm i
  let q := (sixBlockEquiv s).symm j
  obtain ⟨r, e⟩ := q_cross g T p.1 q.1 p.2 q.2
  refine ⟨r, ?_⟩
  change ((crossGram (fun k => SOGroup.ratToReal (g k)) (SOGroup.ratToReal T)
    p.1 q.1 p.2 q.2 : ℝ) : ℂ) = _
  rw [e]
  norm_cast

theorem rational_six_proj (s : ℕ) (i : Fin 6) : RatMat (sixBlockProj s i) := by
  intro j k
  rw [sixBlockProj, Matrix.diagonal_apply]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩

end QuantumSynergy
