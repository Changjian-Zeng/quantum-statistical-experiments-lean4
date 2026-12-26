import AngleDisk

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

structure Trial (X Y : Matrix I I ℂ) (S T : Matrix O O ℂ) where
  R : Type
  [finite : Fintype R]
  D : Type
  [branches : Fintype D]
  src : Disk
  dst : R → Disk
  move : R → ℝ
  A : R → Matrix O O ℂ
  B : R → Matrix O O ℂ
  left : ∀ r, (A r).PosSemidef
  right : ∀ r, (B r).PosSemidef
  play : ∀ c : Disk, ∃ K : R → D → Matrix (Bool × O) (I × Bool) ℂ,
    (∑ r, ∑ j, (K r j)ᴴ * K r j = 1) ∧
    (∀ r, applyFamily (K r) (X ⊗ₖ ray north) = ray north ⊗ₖ (S * A r * Sᴴ)) ∧
    (∀ r, applyFamily (K r) (Y ⊗ₖ ray (south (c * src).val)) =
      ray (south (c * dst r).val) ⊗ₖ (T * B r * Tᴴ))

attribute [instance] Trial.finite Trial.branches

namespace Trial

def translate (u : Trial X Y S T) (c : Disk) : Trial X Y S T :=
  {u with
    src := c*u.src
    dst := fun r => c*u.dst r
    play := fun d => by simpa only [mul_assoc] using u.play (d*c)}

end Trial

abbrev Signal (O : Type) := Disk → Matrix O O ℂ × Matrix O O ℂ

def mass (x : Disk) : Signal O →L[ℝ] ℝ where
  toFun F := (F x).1.trace.re + (F x).2.trace.re
  map_add' F G := by simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,trace_add,Complex.add_re]; ring
  map_smul' a F := by
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,trace_smul,Complex.real_smul,
      Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul,mul_add]
  cont := by unfold Matrix.trace; simp only [Matrix.diag_apply]; fun_prop

def readout (x : Disk) (A B : Matrix O O ℂ) : Signal O →L[ℝ] ℝ where
  toFun F := ((F x).1 * A).trace.re + ((F x).2 * B).trace.re
  map_add' F G := by
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,Matrix.add_mul,trace_add,Complex.add_re]
    ring
  map_smul' a F := by
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,trace_smul,Complex.real_smul,
      Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul,mul_add]
  cont := by unfold Matrix.trace; simp only [Matrix.diag_apply]; fun_prop

def flow (s C : ℝ) (u : Trial X Y S T) : Signal O →L[ℝ] ℝ :=
  (∑ r, readout (u.dst r) (exp (s*u.move r) • u.A r) (exp ((s-1)*u.move r) • u.B r)) -
    C • mass u.src

theorem mass_apply (x : Disk) (F : Signal O) :
    mass x F = (F x).1.trace.re + (F x).2.trace.re := rfl

theorem flow_apply (s C : ℝ) (u : Trial X Y S T) (F : Signal O) :
    flow s C u F = (∑ r,
      (exp (s*u.move r) * ((F (u.dst r)).1 * u.A r).trace.re +
       exp ((s-1)*u.move r) * ((F (u.dst r)).2 * u.B r).trace.re)) - C * mass u.src F := by
  simp only [flow,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  change ((F _).1 * _).trace.re + ((F _).2 * _).trace.re = _
  simp only [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

def shift (c : Disk) : Signal O →L[ℝ] Signal O where
  toFun F x := F (c*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem flow_shift (s C : ℝ) (u : Trial X Y S T) (F : Signal O) (c : Disk) :
    flow s C u (shift c F) = flow s C (u.translate c) F := by
  rw [flow_apply,flow_apply]
  rfl

theorem shift_comm (c d : Disk) :
    Function.Commute (shift c : Signal O →L[ℝ] Signal O) (shift d) := by
  intro F
  funext x
  exact congrArg F (mul_left_comm d c x)

end AngleExtension
