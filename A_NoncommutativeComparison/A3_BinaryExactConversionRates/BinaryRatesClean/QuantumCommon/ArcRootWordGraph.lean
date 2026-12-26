import UseExchange

/-! Relative letters at all integer multiples of a half modular shift.
Only finite words and their finite complex linear combinations enter. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

def arcRootShift (R : Sq I) (a : ℤ) (D : Sq I) : Sq I :=
  mpow R (a/2) * D * mpow R (-(a:ℝ)/2)

def arcRootLetter (X : τ → Sq I) (u : τ) (e : τ × ℤ) : Sq I :=
  arcRootShift (X u) e.2 (indexRelative (X u) (X e.1))

def arcRootShifted (X : τ → Sq I) (u : τ) (l : List (τ × ℤ)) : ℂ :=
  (indexWord (arcRootLetter X u) l * X u).trace

inductive ArcRootLink (X : τ → Sq I) (Y : τ → Sq J) (u : τ) : Sq I → Sq J → Prop
  | word (l : List (τ × ℤ)) :
      ArcRootLink X Y u (indexWord (arcRootLetter X u) l) (indexWord (arcRootLetter Y u) l)
  | add {A B C D} : ArcRootLink X Y u A B → ArcRootLink X Y u C D →
      ArcRootLink X Y u (A+C) (B+D)
  | smul (c : ℂ) {A B} : ArcRootLink X Y u A B → ArcRootLink X Y u (c • A) (c • B)

variable {A C : Sq I} {B D : Sq J}

theorem ArcRootLink.one : ArcRootLink X Y u 1 1 := .word []

theorem ArcRootLink.zero : ArcRootLink X Y u 0 0 := by
  simpa using (ArcRootLink.smul (X := X) (Y := Y) (u := u) 0 .one)

theorem ArcRootLink.sub (h : ArcRootLink X Y u A B) (g : ArcRootLink X Y u C D) :
    ArcRootLink X Y u (A-C) (B-D) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem ArcRootLink.relative (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i)) (i : τ) :
    ArcRootLink X Y u (indexRelative (X u) (X i)) (indexRelative (Y u) (Y i)) := by
  simpa [indexWord,arcRootLetter,arcRootShift,frame_mpow_zero (hx u).1,
    frame_mpow_zero (hy u).1] using ArcRootLink.word (X := X) (Y := Y) (u := u) [(i,0)]

theorem ArcRootLink.mul (h : ArcRootLink X Y u A B) (g : ArcRootLink X Y u C D) :
    ArcRootLink X Y u (A*C) (B*D) := by
  induction h with
  | word l =>
    induction g with
    | word m => simpa [indexWord] using ArcRootLink.word (X := X) (Y := Y) (u := u) (l++m)
    | add _ _ h₁ h₂ => rw [Matrix.mul_add,Matrix.mul_add]; exact h₁.add h₂
    | smul c _ h => rw [Matrix.mul_smul,Matrix.mul_smul]; exact h.smul c
  | add _ _ h₁ h₂ => rw [Matrix.add_mul,Matrix.add_mul]; exact h₁.add h₂
  | smul c _ h => rw [Matrix.smul_mul,Matrix.smul_mul]; exact h.smul c

private theorem arcRootWord_star (hx : ∀ i, State (X i)) (u : τ) (l : List (τ × ℤ)) :
    (indexWord (arcRootLetter X u) l)ᴴ =
      indexWord (arcRootLetter X u) (l.reverse.map (fun e => (e.1,-e.2))) := by
  induction l with
  | nil => exact conjTranspose_one
  | cons e l ih =>
    have he : (arcRootLetter X u e)ᴴ = arcRootLetter X u (e.1,-e.2) := by
      simp only [arcRootLetter,arcRootShift,conjTranspose_mul,
        (mpow_posDef (hx u).1 _).1.eq,(indexRelative_pos (hx u).1 (hx e.1).1).1.eq,
        Int.cast_neg,neg_neg,Matrix.mul_assoc]
    simpa only [indexWord,List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,
      List.prod_append,List.map_nil,List.prod_nil,Matrix.mul_one,conjTranspose_mul,he]
      using congrArg (fun Z => Z * arcRootLetter X u (e.1,-e.2)) ih

theorem ArcRootLink.star (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h : ArcRootLink X Y u A B) : ArcRootLink X Y u Aᴴ Bᴴ := by
  induction h with
  | word l => rw [arcRootWord_star hx,arcRootWord_star hy]; exact .word _
  | add _ _ h₁ h₂ => rw [conjTranspose_add,conjTranspose_add]; exact h₁.add h₂
  | smul c _ h => rw [conjTranspose_smul,conjTranspose_smul]; exact h.smul _

private theorem arcRootWord_shift (hx : ∀ i, State (X i)) (u : τ) (a : ℤ) (l : List (τ × ℤ)) :
    arcRootShift (X u) a (indexWord (arcRootLetter X u) l) =
      indexWord (arcRootLetter X u) (l.map (fun e => (e.1,a+e.2))) := by
  have hr := (hx u).1
  induction l with
  | nil =>
    simp only [indexWord,List.map_nil,List.prod_nil,arcRootShift,Matrix.mul_one,← mpow_add hr,
      show (a:ℝ)/2 + -a/2 = 0 by ring,frame_mpow_zero hr]
  | cons e l ih =>
    change arcRootShift (X u) a (arcRootLetter X u e * indexWord (arcRootLetter X u) l) =
      arcRootLetter X u (e.1,a+e.2) * indexWord (arcRootLetter X u) (l.map _)
    rw [← ih]
    simp only [arcRootLetter,arcRootShift,Int.cast_add,
      show ((a:ℝ)+e.2)/2 = a/2 + e.2/2 by ring,
      show -((a:ℝ)+e.2)/2 = -e.2/2 + -a/2 by ring,mpow_add hr,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mpow (X u) (-a/2)) (mpow (X u) (a/2)),← mpow_add hr,
      show -(a:ℝ)/2 + a/2 = 0 by ring,frame_mpow_zero hr,Matrix.one_mul]

theorem ArcRootLink.shift (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h : ArcRootLink X Y u A B) (a : ℤ) :
    ArcRootLink X Y u (arcRootShift (X u) a A) (arcRootShift (Y u) a B) := by
  induction h with
  | word l => rw [arcRootWord_shift hx,arcRootWord_shift hy]; exact .word _
  | add _ _ h₁ h₂ =>
    simpa only [arcRootShift,Matrix.mul_add,Matrix.add_mul] using h₁.add h₂
  | smul c _ h =>
    simpa only [arcRootShift,Matrix.mul_smul,Matrix.smul_mul] using h.smul c

theorem ArcRootLink.trace (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l)
    (h : ArcRootLink X Y u A B) : (A * X u).trace = (B * Y u).trace := by
  induction h with
  | word l => exact he l
  | add _ _ h₁ h₂ => rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,h₁,h₂]
  | smul c _ h => rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,h]

end QuantumCommon
