import QuantumSpectral.Basic

/-! Local estimates for a sequential projective test with two decisions. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P X T : Mat ι}

private theorem remaining (hp : Proj P) : Proj (1-P) := by
  constructor
  · rw [conjTranspose_sub, conjTranspose_one, hp.1]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hp.2,
      sub_self, sub_zero]

private theorem step_complement (s : Bool) (hp : Proj P) (T : Mat ι) :
    1 - step s P T = step (!s) P (1-T) := by
  have q : (1-P) * (1-T) * (1-P) = (1-P) - (1-P) * T * (1-P) := by
    rw [Matrix.mul_sub (1-P) 1 T, Matrix.mul_one, Matrix.sub_mul _ _ (1-P), (remaining hp).2]
  cases s <;> simp [step, q] <;> abel

private theorem positive_step (s : Bool) (hp : Proj P) (ht : T.PosSemidef) :
    (step s P T).PosSemidef := by
  have pos := ht.conjTranspose_mul_mul_same (1-P)
  rw [(remaining hp).1] at pos
  refine Matrix.PosSemidef.add ?_ pos
  have proj := Matrix.posSemidef_conjTranspose_mul_self P
  rw [hp.1, hp.2] at proj
  split
  · exact proj
  · exact Matrix.PosSemidef.zero

theorem step_eff (s : Bool) (hp : Proj P) (ht : Eff T) : Eff (step s P T) := by
  refine ⟨positive_step s hp ht.1, ?_⟩
  rw [step_complement s hp T]
  exact positive_step _ hp ht.2

omit [DecidableEq ι] in
private theorem square_nonnegative (Y : Mat ι) : 0 ≤ sq Y :=
  (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

omit [DecidableEq ι] in
private theorem projected (hp : Proj P) (Y : Mat ι) :
    sq (P*Y) = (Yᴴ * P * Y).trace.re := by
  rw [sq, conjTranspose_mul, hp.1, ← Matrix.mul_assoc, Matrix.mul_assoc Yᴴ P P, hp.2]

private theorem split_square (hp : Proj P) (Y : Mat ι) :
    sq (P*Y) + sq ((1-P)*Y) = sq Y := by
  rw [projected hp, projected (remaining hp), Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    trace_sub, Complex.sub_re, sq]
  abel

omit [DecidableEq ι] in
private theorem square_estimate (A B : Mat ι) : sq A ≤ 2 * sq (A-B) + 2 * sq B := by
  have pos := square_nonnegative (A - B - B)
  simp only [sq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Complex.sub_re] at pos ⊢
  linarith only [pos]

private theorem error_split (s t : Bool) (hp : Proj P) (T Y : Mat ι) :
    err s (step t P T) Y =
      (if s = t then 0 else sq (P*Y)) + err s T ((1-P)*Y) := by
  have id : (if s then 1-step t P T else step t P T) =
      (if s = t then 0 else P) + (1-P) * (if s then 1-T else T) * (1-P) := by
    cases s
    · cases t <;> simp [step]
    · simp only [↓reduceIte, step_complement t hp T]
      cases t <;> simp [step]
  unfold err
  rw [id, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re,
    conjTranspose_mul, (remaining hp).1, projected hp]
  by_cases e : s = t <;> simp [e, Matrix.mul_assoc]

private theorem error_le (s : Bool) (ht : Eff T) (Z : Mat ι) : err s T Z ≤ sq Z := by
  have pos : (1 - (if s then 1-T else T)).PosSemidef := by
    split
    · rw [sub_sub_cancel]; exact ht.1
    · exact ht.2
  have bound := (Complex.le_def.mp (pos.conjTranspose_mul_mul_same Z).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    Complex.zero_re] at bound
  exact sub_nonneg.mp bound

theorem step_hit (s : Bool) (hp : Proj P) (ht : Eff T) (Y : Mat ι) :
    err s (step s P T) Y ≤ 2 * sq (Y-P) := by
  simp only [error_split s s hp, ↓reduceIte, zero_add]
  refine (error_le s ht _).trans ?_
  have split := split_square hp (Y-P)
  have cancel : (1-P)*P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hp.2, sub_self]
  rw [Matrix.mul_sub (1-P), cancel, sub_zero] at split
  linarith only [split, square_nonnegative (P*(Y-P)), square_nonnegative (Y-P)]

/-- A different block contributes at most four times its trace overlap. -/
theorem step_other (s t : Bool) (hp : Proj P) (hx : Proj X) (T Y : Mat ι) :
    err s (step t P T) Y - 2 * sq (Y-X) ≤
      err s T ((1-P)*Y) - 2 * sq ((1-P)*Y-X) + 4 * (P*X).trace.re := by
  have old := split_square hp (Y-X)
  rw [Matrix.mul_sub P, Matrix.mul_sub (1-P)] at old
  have new := split_square hp ((1-P)*Y-X)
  have cancel : P*(1-P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hp.2, sub_self]
  have neg : sq (-(P*X)) = sq (P*X) := by simp [sq]
  rw [Matrix.mul_sub P, ← Matrix.mul_assoc P, cancel, Matrix.zero_mul, zero_sub, neg,
    Matrix.mul_sub (1-P), ← Matrix.mul_assoc (1-P), (remaining hp).2] at new
  have overlap : sq (P*X) = (P*X).trace.re := by
    rw [projected hp, hx.1, trace_mul_cycle, hx.2, trace_mul_comm]
  have extra : (if s = t then 0 else sq (P*Y)) ≤ sq (P*Y) := by
    split
    · exact square_nonnegative _
    · exact le_rfl
  rw [error_split s t hp]
  linarith only [old, new, overlap, extra, square_estimate (P*Y) (P*X)]

end QuantumSpectral
