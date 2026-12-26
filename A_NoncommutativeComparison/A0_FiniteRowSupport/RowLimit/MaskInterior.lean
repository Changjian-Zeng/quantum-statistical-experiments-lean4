import MaskLaw
import MaskStrict

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}

open PositiveCharacters (Strict)

theorem Additive.one_point (hf : Additive F) (v : Letter X) (hv : Strict v.x) :
    F (state (onePoint v hv)) = value F v := by
  have h := hf.total (onePoint v hv)
  change F (state (onePoint v hv)) = ∑ _ : Unit, value F v at h
  simpa using h

theorem Character.value_pos (hf : Character F) (v : Letter X) (hv : Strict v.x) :
    0 < value F v := by
  rw [← hf.one_point v hv]
  exact hf.pos _

theorem Character.interior (hf : Character F) :
    PositiveCharacters.Character (continuousPart F) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [continuousPart,dite_eq_left hx]
    exact hf.value_pos _ fun _ => hx _
  · rw [continuousPart,dite_eq_left PositiveCharacters.strict_one]
    exact hf.value_one
  intro x hx y hy
  have h : Strict (x*y) := fun i => mul_pos (hx i) (hy i)
  unfold continuousPart
  rw [dite_eq_left h,dite_eq_left hx,dite_eq_left hy,← hf.value_mul]
  rfl

theorem Character.degree (hf : Character F) :
    PositiveCharacters.DegreeOne (continuousPart F) := by
  intro a ha x hx
  let c : T → ℝ := fun _ => a
  have hc : Strict c := fun _ => ha
  change continuousPart F (c*x) = a * continuousPart F x
  rw [hf.interior.mul c hc x hx,continuousPart,dite_eq_left hc,
    ← hf.one_point _ (fun _ => ha)]
  exact congrArg (· * continuousPart F x) (hf.scalar_eq ha)

theorem Additive.interior_super (hf : Additive F) (hm : Smaller F) :
    PositiveCharacters.Super (continuousPart F) := by
  intro x hx y hy
  have h : Strict (x+y) := fun i => add_pos (hx i) (hy i)
  unfold continuousPart
  rw [dite_eq_left h,dite_eq_left hx,dite_eq_left hy]
  exact hf.super hm _ _

theorem Additive.interior_sub (hf : Additive F) (hm : Larger F) :
    PositiveCharacters.Sub (continuousPart F) := by
  intro x hx y hy
  have h : Strict (x+y) := fun i => add_pos (hx i) (hy i)
  unfold continuousPart
  rw [dite_eq_left h,dite_eq_left hx,dite_eq_left hy]
  exact hf.sub hm _ _

variable [Fintype T]

def LowOnPositive (F : RowCompare.System X → ℝ) (w : Weights T) :=
  ∀ v : Letter X, Strict v.x → log (value F v) = meanLog w v.x

def HighOnPositive (F : RowCompare.System X → ℝ) (i : T) (w : Weights T) (q : ℝ) :=
  ∀ v : Letter X, Strict v.x →
    log (value F v) = log (v.x i) + q * (log (v.x i) - meanLog w v.x)

theorem Character.interior_low (hf : Character F) (hm : Smaller F) :
    ∃ w : Weights T, LowOnPositive F w := by
  obtain ⟨w,n,u,h⟩ := PositiveCharacters.super_form hf.interior hf.degree (hf.interior_super hm)
  refine ⟨⟨w,n,u⟩,fun v hv => ?_⟩
  rw [← continuousPart_eq v hv]
  exact (h _ hv).2

theorem Character.interior_high (hf : Character F) (hm : Larger F) :
    ∃ (i : T) (w : Weights T) (q : ℝ), 0 ≤ q ∧ (0 < q → w.w i = 0) ∧ HighOnPositive F i w q := by
  rcases PositiveCharacters.sub_weights hf.interior hf.degree (hf.interior_sub hm)
    with ⟨i,p⟩|⟨i,q,w,hq,n,u,z,h⟩
  · let w : Weights T := ⟨fun j => if j = i then 1 else 0,fun j => by split <;> norm_num,by simp⟩
    refine ⟨i,w,0,le_rfl,by simp,fun v hv => ?_⟩
    rw [← continuousPart_eq v hv,p _ hv,zero_mul,add_zero]
  refine ⟨i,⟨w,n,u⟩,q,hq.le,fun _ => z,fun v hv => ?_⟩
  rw [← continuousPart_eq v hv]
  exact h _ hv

end RowMask
