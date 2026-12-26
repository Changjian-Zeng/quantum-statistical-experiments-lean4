import SlopeLabels

noncomputable section
namespace FlagSlopes
open Real Matrix QuantumFlags
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]

structure Instrument (I O : Type) [DecidableEq I] [Fintype O] where
  J : Type
  [finite : Fintype J]
  move : J → ℝ
  K : J → Matrix O I ℂ
  tp : ∑ j, (K j)ᴴ * K j = 1

attribute [instance] Instrument.finite

def factor (t h : ℝ) := if t = 0 then h else (exp (t*h)-1)/t

namespace Instrument

variable (m : Instrument I O)

def branch (X : Matrix I I ℂ) (j : m.J) := m.K j * X * (m.K j)ᴴ

def shifted (X : Matrix I I ℂ) (t : ℝ) :=
  ∑ j, exp (t*m.move j) • m.branch X j

def moment (X : Matrix I I ℂ) (t : ℝ) :=
  ∑ j, factor t (m.move j) * (m.branch X j).trace.re

def centered (X : Matrix I I ℂ) (W : Matrix O O ℂ) (t : ℝ) :=
  m.shifted X t - (m.shifted X t).trace.re • W

theorem mass (X : Matrix I I ℂ) (tx : X.trace = 1) :
    ∑ j, (m.branch X j).trace.re = 1 := by
  simp only [branch,trace_mul_cycle _ X,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,
    m.tp,Matrix.one_mul,tx,Complex.one_re]

theorem trace_formula (X : Matrix I I ℂ) (tx : X.trace = 1) (t : ℝ) :
    (m.shifted X t).trace.re = 1 + t*m.moment X t := by
  have e (h : ℝ) : exp (t*h) = 1+t*factor t h := by
    unfold factor
    split
    · simp_all
    rw [mul_div_cancel₀ _ (by assumption)]
    ring
  rw [shifted,Matrix.trace_sum,Complex.re_sum,moment,Finset.mul_sum,
    ← m.mass X tx,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,e]
    ring

theorem moment_zero {X : Matrix I I ℂ} {t : ℝ} (tx : X.trace = 1)
    (h : (m.shifted X t).trace = 1)
    (e : t = 0 → ∑ j, m.move j * (m.branch X j).trace.re = 0) :
    m.moment X t = 0 := by
  by_cases a : t = 0
  · simpa [moment,factor,a] using e a
  have g := m.trace_formula X tx t
  rw [h,Complex.one_re] at g
  exact (mul_eq_zero.mp (by linarith only [g] : t*m.moment X t = 0)).resolve_left a

theorem normalized_iff {X : Matrix I I ℂ} {U W : Matrix O O ℂ} {t : ℝ}
    (tx : X.trace = 1) :
    m.centered X W t = U-W ∧ m.moment X t = 0 ↔
    m.shifted X t = U ∧ m.moment X t = 0 := by
  have eq (h : m.moment X t = 0) :
      m.centered X W t = U-W ↔ m.shifted X t = U := by
    rw [centered,m.trace_formula X tx,h,mul_zero,add_zero,one_smul,sub_left_inj]
  exact ⟨fun h => ⟨(eq h.2).mp h.1,h.2⟩,fun h => ⟨(eq h.2).mpr h.1,h.2⟩⟩

end Instrument

variable {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def Test (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (s : ℝ) : Prop :=
  ∃ m : Instrument I O,
    m.shifted X s = U ∧ m.shifted Y (s-1) = V ∧
    m.moment X s = 0 ∧ m.moment Y (s-1) = 0

theorem test_iff (tx : X.trace = 1) (ty : Y.trace = 1) (W : Matrix O O ℂ) (s : ℝ) :
    Test X Y U V s ↔ ∃ m : Instrument I O,
      (m.centered X W s = U-W ∧ m.moment X s = 0) ∧
      (m.centered Y W (s-1) = V-W ∧ m.moment Y (s-1) = 0) := by
  simp only [Test,Instrument.normalized_iff _ tx,Instrument.normalized_iff _ ty]
  exact exists_congr fun _ => by tauto

end FlagSlopes

