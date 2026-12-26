import MaskLetter
import RowScalars
import PositiveCharacters

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}


def representative (X : Table T) (i : T) :=
  Classical.choose (show ∃ j, X.row j = X.row i from ⟨i,rfl⟩)

theorem representative_row (X : Table T) (i : T) :
    X.row (representative X i) = X.row i :=
  Classical.choose_spec (show ∃ j, X.row j = X.row i from ⟨i,rfl⟩)

theorem representative_eq {i j : T} (h : X.row i = X.row j) :
    representative X i = representative X j := by
  unfold representative
  congr 1
  exact funext (fun k => by rw [h])


open PositiveCharacters (Strict)

def restrictLetter (X : Table T) (x : T → ℝ) (hx : Strict x) : Letter X where
  x i := x (representative X i)
  nn _ := (hx _).le
  equal _ _ h := congrArg x (representative_eq h)
  inc _ _ _ _ := (hx _).ne'

def continuousPart (F : RowCompare.System X → ℝ) (x : T → ℝ) : ℝ :=
  if hx : Strict x then value F (restrictLetter X x hx) else 0

theorem continuousPart_eq (v : Letter X) (hv : Strict v.x) :
    continuousPart F v.x = value F v := by
  rw [continuousPart,dite_eq_left hv]
  exact congrArg (value F) (Letter.ext (fun i => v.equal _ _ (representative_row X i)))

def onePoint (v : Letter X) (hv : Strict v.x) : ArrayTable X where
  I := Unit
  row i _ := v.x i
  nn i _ := v.nn i
  equal i j h := funext fun _ => v.equal i j h
  inc i j h _ := v.inc i j h
  common := ⟨(),fun i => (hv i).ne'⟩

def scalar (F : RowCompare.System X → ℝ) (p : ℝ) :=
  if h : 0 < p then F (state (weight X p h)) else 0

theorem Character.scalar_eq (hf : Character F) {p : ℝ} (hp : 0 < p) :
    F (state (weight X p hp)) = p := by
  have pos : ∀ a, 0 < a → 0 < scalar F a := by
    intro a ha
    rw [scalar,dite_eq_left ha]
    exact hf.pos _
  have mul : ∀ a, 0 < a → ∀ b, 0 < b → scalar F (a*b) = scalar F a * scalar F b := by
    intro a ha b hb
    simp only [scalar,dite_eq_left ha,dite_eq_left hb,dite_eq_left (mul_pos ha hb)]
    rw [RowCompare.scalar_mul X ha hb,hf.mul]
  have sum : ∀ a, 0 < a → ∀ b, 0 < b → scalar F (a+b) = scalar F a + scalar F b := by
    intro a ha b hb
    simp only [scalar,dite_eq_left ha,dite_eq_left hb,dite_eq_left (add_pos ha hb)]
    rw [RowCompare.scalar_sum X ha hb,hf.sum]
  have one : scalar F 1 = 1 := by
    rw [scalar,dite_eq_left zero_lt_one]
    exact hf.one
  have two : scalar F 2 = 2 := by
    have e := sum 1 zero_lt_one 1 zero_lt_one
    rw [one,one_add_one_eq_two] at e
    exact e
  have bound : ∃ M, ∀ a ∈ Set.Icc (1:ℝ) 2, scalar F a ≤ M := by
    refine ⟨2,fun a ha => ?_⟩
    rcases ha.2.eq_or_lt with e|e
    · exact (e ▸ two.le : scalar F a ≤ 2)
    have r := sum a (lt_of_lt_of_le zero_lt_one ha.1) (2-a) (sub_pos.mpr e)
    rw [add_sub_cancel,two] at r
    linarith [pos _ (sub_pos.mpr e)]
  obtain ⟨b,hb⟩ := PositiveCharacters.scalar_power (scalar F) pos mul bound
  have key : b = 1 := by
    apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 2)).injective
    dsimp
    rw [← hb 2 (by norm_num),two,Real.rpow_one]
  have eq := hb p hp
  rw [scalar,dite_eq_left hp,key,Real.rpow_one] at eq
  exact eq

end RowMask
