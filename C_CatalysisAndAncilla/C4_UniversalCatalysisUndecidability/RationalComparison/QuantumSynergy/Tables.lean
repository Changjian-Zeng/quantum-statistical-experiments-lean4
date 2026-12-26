import QuantumSynergy.FrameData
import QuantumSynergy.TaskData

namespace QuantumSynergy
open MultiHypCatalysis Matrix
variable {h d : ℕ}

abbrev Table (h d : ℕ) := Fin h → Matrix (Fin d) (Fin d) ℚ

noncomputable def interpret (X : Table h d) : Experiment h d :=
  fun i => (X i).map fun x => (x:ℂ)

theorem table_rational (X : Table h d) : RatExp (interpret X) :=
  fun i a b => ⟨X i a b,rfl⟩

theorem table_iff (X : Experiment h d) : RatExp X ↔ ∃ T : Table h d, interpret T = X := by
  constructor
  · intro hX
    unfold RatExp RatMat at hX
    choose q eq using hX
    exact ⟨fun i => Matrix.of (q i),funext fun i => Matrix.ext fun a b => (eq i a b).symm⟩
  · rintro ⟨T,rfl⟩
    exact table_rational T

def inCode (q h : ℕ) : Table h (h+1) :=
  let b := (1 / (h:ℚ)) ^ ((q+4)*h)
  let a := (1-b)/((h:ℚ)-1)
  fun i => Matrix.diagonal fun x =>
    if x = 0 then a-b else if x = i.succ then
      ((h:ℚ)-2)*a - ((h:ℚ)-3)*b else b

def outCode (q h : ℕ) : Table h h :=
  let b := (1 / (h:ℚ)) ^ ((q+4)*h)
  let a := (1-b)/((h:ℚ)-1)
  fun i => Matrix.diagonal fun x => if x = i then b else a

theorem in_spec (q h : ℕ) : interpret (inCode q h) = sourceAt q h := by
  funext i
  ext x y
  simp only [interpret, inCode, sourceAt, inputLaw, Matrix.map_apply, Matrix.diagonal_apply,
    peak, common, large, small]
  split_ifs <;> push_cast <;> rfl

theorem out_spec (q h : ℕ) : interpret (outCode q h) = targetAt q h := by
  funext i
  ext x y
  simp only [interpret, outCode, targetAt, outputLaw, Matrix.map_apply, Matrix.diagonal_apply,
    large, small]
  split_ifs <;> push_cast <;> rfl

theorem task_tables (q h : ℕ) : RatExp (sourceAt q h) ∧ RatExp (targetAt q h) :=
  ⟨(table_iff _).mpr ⟨_,in_spec q h⟩,(table_iff _).mpr ⟨_,out_spec q h⟩⟩

end QuantumSynergy
