import MultiHypCatalysis.SixHypUndecidability

/-! Rational computation of the six Gram blocks before reindexing. -/
namespace QuantumSynergy.SixBlocks
open MultiHypCatalysis Matrix

variable {s : ℕ}

private def predecessor : (n : ℕ) → Fin n → Fin n
  | 0 => id
  | n + 1 => fun j => ⟨(j.val + n) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

private def slots (prev : Fin s → Fin s) (M : Fin s → Matrix (Fin 6) (Fin 6) ℚ) :
    Matrix (SlotIdx s) (SlotIdx s) ℚ :=
  Matrix.of fun p q =>
    match p, q with
    | .inl (j,r,c), .inl (k,t,u) => if k = prev j ∧ c = u then M j r t else 0
    | .inr a, .inr b => if a = b then 1 else 0
    | _, _ => 0

private def step (g : Fin s → Matrix (Fin 6) (Fin 6) ℚ) (i j : Fin 6) :
    Matrix (SlotIdx s) (SlotIdx s) ℚ :=
  if i = 2 ∧ j = 3 then slots (predecessor s) (fun _ => 1)
  else if i = 3 ∧ j = 2 then (slots (predecessor s) (fun _ => 1))ᵀ
  else if i = 3 ∧ j = 4 then slots id g
  else if i = 4 ∧ j = 3 then (slots id g)ᵀ
  else 1

private def left (s : ℕ) : SlotIdx s → ℚ
  | .inl (j,r,c) => if j.val = 0 then (if r = c then 1 else 0) else 0
  | .inr 0 => 3
  | .inr 1 => 0

private def right (s : ℕ) (T : Matrix (Fin 6) (Fin 6) ℚ) : SlotIdx s → ℚ
  | .inl (j,r,c) => if j.val = 0 then T c r else 0
  | .inr 0 => -2
  | .inr 1 => 3

private def row (u : SlotIdx s → ℚ) : Matrix (Fin 1) (SlotIdx s) ℚ := Matrix.of fun _ i => u i
private def col (u : SlotIdx s → ℚ) : Matrix (SlotIdx s) (Fin 1) ℚ := Matrix.of fun i _ => u i

private def scale {α β : Type} (A : Matrix α β ℚ) := (1 / 100 : ℚ) • A

def gram (g : Fin s → Matrix (Fin 6) (Fin 6) ℚ) (T : Matrix (Fin 6) (Fin 6) ℚ) :
    (i j : Fin 6) → Matrix (BlockSpace s i) (BlockSpace s j) ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => (1 : Matrix (Fin 1) (Fin 1) ℚ)
  | ⟨0, _⟩, ⟨1, _⟩ => scale (row (left s))
  | ⟨0, _⟩, ⟨2, _⟩ => scale (row (left s))
  | ⟨0, _⟩, ⟨3, _⟩ => scale (row (left s))
  | ⟨0, _⟩, ⟨4, _⟩ => scale (row (left s))
  | ⟨0, _⟩, ⟨5, _⟩ => scale (1 : Matrix (Fin 1) (Fin 1) ℚ)
  | ⟨1, _⟩, ⟨0, _⟩ => scale (col (left s))
  | ⟨1, _⟩, ⟨1, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℚ)
  | ⟨1, _⟩, ⟨2, _⟩ => scale (step g 1 2)
  | ⟨1, _⟩, ⟨3, _⟩ => scale (step g 1 3)
  | ⟨1, _⟩, ⟨4, _⟩ => scale (step g 1 4)
  | ⟨1, _⟩, ⟨5, _⟩ => scale (col (right s T))
  | ⟨2, _⟩, ⟨0, _⟩ => scale (col (left s))
  | ⟨2, _⟩, ⟨1, _⟩ => scale (step g 2 1)
  | ⟨2, _⟩, ⟨2, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℚ)
  | ⟨2, _⟩, ⟨3, _⟩ => scale (step g 2 3)
  | ⟨2, _⟩, ⟨4, _⟩ => scale (step g 2 4)
  | ⟨2, _⟩, ⟨5, _⟩ => scale (col (right s T))
  | ⟨3, _⟩, ⟨0, _⟩ => scale (col (left s))
  | ⟨3, _⟩, ⟨1, _⟩ => scale (step g 3 1)
  | ⟨3, _⟩, ⟨2, _⟩ => scale (step g 3 2)
  | ⟨3, _⟩, ⟨3, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℚ)
  | ⟨3, _⟩, ⟨4, _⟩ => scale (step g 3 4)
  | ⟨3, _⟩, ⟨5, _⟩ => scale (col (right s T))
  | ⟨4, _⟩, ⟨0, _⟩ => scale (col (left s))
  | ⟨4, _⟩, ⟨1, _⟩ => scale (step g 4 1)
  | ⟨4, _⟩, ⟨2, _⟩ => scale (step g 4 2)
  | ⟨4, _⟩, ⟨3, _⟩ => scale (step g 4 3)
  | ⟨4, _⟩, ⟨4, _⟩ => (1 : Matrix (SlotIdx s) (SlotIdx s) ℚ)
  | ⟨4, _⟩, ⟨5, _⟩ => scale (col (right s T))
  | ⟨5, _⟩, ⟨0, _⟩ => scale (1 : Matrix (Fin 1) (Fin 1) ℚ)
  | ⟨5, _⟩, ⟨1, _⟩ => scale (row (right s T))
  | ⟨5, _⟩, ⟨2, _⟩ => scale (row (right s T))
  | ⟨5, _⟩, ⟨3, _⟩ => scale (row (right s T))
  | ⟨5, _⟩, ⟨4, _⟩ => scale (row (right s T))
  | ⟨5, _⟩, ⟨5, _⟩ => (1 : Matrix (Fin 1) (Fin 1) ℚ)
  | ⟨_ + 6, h⟩, _ => absurd h (by omega)
  | _, ⟨_ + 6, h⟩ => absurd h (by omega)

private def Matches {α β : Type} (A : Matrix α β ℚ) (B : Matrix α β ℝ) :=
  ∀ i j, (A i j : ℝ) = B i j

private theorem ident {α : Type} [DecidableEq α] :
    Matches (1 : Matrix α α ℚ) (1 : Matrix α α ℝ) := by
  intro i j
  by_cases eq : i = j <;> simp [eq, Matrix.one_apply]

private theorem scaled {α β : Type} {A : Matrix α β ℚ} {B : Matrix α β ℝ} (h : Matches A B) :
    Matches (scale A) (gramScale • B) := by
  intro i j
  simp [scale, Matrix.smul_apply, gramScale, h i j]

private theorem slots_correct (σ : Equiv.Perm (Fin s)) (prev : Fin s → Fin s)
    (e : prev = σ.symm) (M : Fin s → Matrix (Fin 6) (Fin 6) ℚ) (g : Fin s → SOGroup 6 ℝ)
    (h : ∀ k, Matches (M k) (g k).mat) : Matches (slots prev M) (slotOp σ g).mat := by
  subst prev
  change Matches (slots _ _) (slotOpMat σ g)
  rintro (⟨j,r,c⟩ | a) (⟨k,t,u⟩ | b) <;> simp [slots, slotOpMat]
  · split <;> first | exact h j r t | norm_num
  · split <;> norm_num

private theorem step_correct (g : Fin s → SOGroup 6 ℚ) (i j : Fin 6) :
    Matches (step (fun k => (g k).mat) i j)
      (internalStepOrth (fun k => SOGroup.ratToReal (g k)) i j).mat := by
  have prev : predecessor s = (cyclicShiftPerm s).symm := by cases s <;> rfl
  have shift : Matches (slots (predecessor s) (fun _ => 1)) (slotShiftOrth s).mat :=
    slots_correct _ _ prev _ _ (fun _ => ident)
  have mult : Matches (slots id (fun k => (g k).mat))
      (slotMultOrth (fun k => SOGroup.ratToReal (g k))).mat :=
    slots_correct 1 id rfl _ _ (fun _ _ _ => rfl)
  unfold internalStepOrth step
  split_ifs
  · exact shift
  · exact fun a b => shift b a
  · exact mult
  · exact fun a b => mult b a
  · exact ident

private theorem left_correct (x : SlotIdx s) : (left s x : ℝ) = uVec s x := by
  rcases x with ⟨j,r,c⟩ | a
  · simp only [left, uVec]
    split_ifs <;> norm_num
  · fin_cases a <;> norm_num [left, uVec]

private theorem right_correct (T : SOGroup 6 ℚ) (x : SlotIdx s) :
    (right s T.mat x : ℝ) = vVec s (SOGroup.ratToReal T) x := by
  rcases x with ⟨j,r,c⟩ | a
  · simp only [right, vVec]
    split
    · rfl
    · norm_num
  · fin_cases a <;> norm_num [right, vVec]

set_option maxHeartbeats 900000 in
theorem gram_correct (g : Fin s → SOGroup 6 ℚ) (T : SOGroup 6 ℚ) (i j : Fin 6) :
    ∀ x y, (gram (fun k => (g k).mat) T.mat i j x y : ℝ) =
      crossGram (fun k => SOGroup.ratToReal (g k)) (SOGroup.ratToReal T) i j x y := by
  have ur : Matches (row (left s)) (rowMat (uVec s)) := fun _ x => left_correct x
  have uc : Matches (col (left s)) (colMat (uVec s)) := fun x _ => left_correct x
  have vr : Matches (row (right s T.mat)) (rowMat (vVec s (SOGroup.ratToReal T))) :=
    fun _ x => right_correct T x
  have vc : Matches (col (right s T.mat)) (colMat (vVec s (SOGroup.ratToReal T))) :=
    fun x _ => right_correct T x
  change Matches (gram _ _ i j) (crossGram _ _ i j)
  fin_cases i <;> fin_cases j <;> simp only [gram, crossGram] <;>
    first
    | exact ident (α := Fin 1)
    | exact ident (α := SlotIdx s)
    | exact scaled (ident (α := Fin 1))
    | exact scaled ur
    | exact scaled uc
    | exact scaled vr
    | exact scaled vc
    | exact scaled (step_correct g _ _)

end QuantumSynergy.SixBlocks
