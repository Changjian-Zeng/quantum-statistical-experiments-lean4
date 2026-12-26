import SpliceReadout
import SpliceLinks
import SpliceTrace

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

def near (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (c d ε : ℝ) (t : Fin n) :=
  |d * w t.succ - c * w t.castSucc - (flux Z w D t.castSucc).re| < ε * (c * w t.castSucc)

def value (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (c d : ℝ) (t : Fin n) :=
  (d * w t.succ - (flux Z w D t.castSucc).re) / (c * w t.castSucc)

omit [DecidableEq I] in
theorem value_near {Z : Matrix I I ℂ} {w : Fin (n+1) → ℝ}
    {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ} {c d ε : ℝ} {t : Fin n}
    (hc : 0 < c) (hw : ∀ j, 0 < w j) (h : near Z w D c d ε t) :
    |value Z w D c d t - 1| < ε := by
  have hp := mul_pos hc (hw t.castSucc)
  rw [value,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp,sub_right_comm]
  exact h

theorem value_solve {Z : Matrix I I ℂ} {w : Fin (n+1) → ℝ}
    {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ} {c d : ℝ} {t : Fin n}
    (hc : 0 < c) (hw : ∀ j, 0 < w j) (tz : Z.trace = 1)
    (im : (flux Z w D t.castSucc).im = 0)
    (h : (Z*F).trace = value Z w D c d t) :
    flux Z w D t.castSucc + (w t.castSucc * (Z*(c • F)).trace -
      w t.succ * (Z*(d • (1 : Matrix I I ℂ))).trace) = 0 := by
  have hp := (mul_pos hc (hw t.castSucc)).ne'
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,trace_smul,trace_smul,h,tz,
    Complex.real_smul,Complex.real_smul,mul_one]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re,
      Complex.zero_re,value]
    field_simp [hp,hc.ne',(hw t.castSucc).ne']
    ring
  simp only [Complex.add_im,im,Complex.sub_im,Complex.im_ofReal_mul,Complex.ofReal_im,
    mul_zero,sub_zero,add_zero,Complex.zero_im]

def Accurate (X Y : Matrix I I ℂ) (a b : Fin (n+1) → ℝ)
    (D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (r ε : ℝ) :=
  ∀ t : Fin n, ∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ c * 2 ≤ r ∧ d ≤ r ∧
    near X a D c d ε t ∧ near Y b D c d ε t

theorem accuracy {p q : ℝ} (pr : Probe X Y E p q)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
      {A B : Fin (n+1) → Fin (n+1) → Matrix O O ℂ} {a b : Fin (n+1) → ℝ} {r : ℝ},
      (∀ j k, Piece X Y (D j k) (A j k) (B j k)) →
      (∀ j, 0 < a j) → (∀ j, 0 < b j) → Accurate X Y a b D r ε →
      ∀ t, link X Y a b D r t := by
  obtain ⟨ε,he,h⟩ := readout_near pr tx ty
  refine ⟨ε,he,?_⟩
  intro n D A B a b r P ha hb H t
  obtain ⟨c,d,hc,hd,cp,dp,u,v⟩ := H t
  obtain ⟨L,pl,bl,x,y⟩ := h _ _ (value_near hc ha u) (value_near hc hb v)
  have lr := flux_real P hx hy a b t.castSucc
  refine ⟨c • L,d • (1 : Matrix I I ℂ),smul_nonneg hc.le pl,smul_nonneg hd zero_le_one,
    ?_,smul_le_smul_of_nonneg_right dp zero_le_one,
    value_solve hc ha tx lr.1 x,value_solve hc hb ty lr.2 y⟩
  refine (smul_le_smul_of_nonneg_left bl hc.le).trans ?_
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right cp zero_le_one

end FlagSplice
