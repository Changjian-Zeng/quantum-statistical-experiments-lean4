import UseExchange

/-! With two rows the relative alphabet for either anchor consists of the
identity and one observable. Every ordered word therefore survives
simultaneous transposition, even with independent real powers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I τ : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I} {R : Sq I}

theorem arcRootWord_commute (hx : ∀ i, State (X i)) (u i j : Fin 2) :
    Commute (indexRelative (X u) (X i)) (indexRelative (X u) (X j)) := by
  have h : indexRelative (X u) (X u) = 1 := (mean_sqrt_products (hx u).1).2.2.2
  by_cases e : i = u
  · rw [e,h]
    exact Commute.one_left _
  by_cases f : j = u
  · rw [f,h]
    exact Commute.one_right _
  rw [show i = j by omega]

private theorem arcRootWord_mul {A : Sq I} {Z : τ → Sq I}
    (h : ∀ i, Commute A (Z i)) (l : List τ) : Commute A (indexWord Z l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih => exact (h i).mul_right ih

theorem arcRootWord_transpose {Z : τ → Sq I} (hc : ∀ i j, Commute (Z i) (Z j))
    (l : List τ) : indexWord (fun i => (Z i)ᵀ) l = (indexWord Z l)ᵀ := by
  induction l with
  | nil => exact transpose_one.symm
  | cons i l ih =>
    change (Z i)ᵀ * indexWord (fun j => (Z j)ᵀ) l = (Z i * indexWord Z l)ᵀ
    rw [ih,← transpose_mul,(arcRootWord_mul (hc i) l).eq]

theorem arcRootWord_relative (hr : R.PosDef) (A : Sq I) :
    indexRelative Rᵀ Aᵀ = (indexRelative R A)ᵀ := by
  rw [indexRelative,indexRelative,mpow_transpose hr,transpose_mul,transpose_mul,
    Matrix.mul_assoc]

def arcRootWordTimed (X : Fin 2 → Sq I) (u : Fin 2) (l : List (Fin 2 × ℝ)) : ℂ :=
  (mpow (X u) (1/2) *
    indexWord (fun e : Fin 2 × ℝ => mpow (indexRelative (X u) (X e.1)) e.2) l *
    mpow (X u) (1/2)).trace

theorem arcRootWord_timed (hx : ∀ i, State (X i)) (u : Fin 2) (l : List (Fin 2 × ℝ)) :
    arcRootWordTimed (fun j => (X j)ᵀ) u l = arcRootWordTimed X u l := by
  let Z := fun e : Fin 2 × ℝ => mpow (indexRelative (X u) (X e.1)) e.2
  have hc (i j : Fin 2 × ℝ) : Commute (Z i) (Z j) :=
    ((arcRootWord_commute hx u i.1 j.1).cfc_real (fun x => x ^ i.2)).symm.cfc_real
      (fun x => x ^ j.2) |>.symm
  have h (e : Fin 2 × ℝ) :
      mpow (indexRelative (X u)ᵀ (X e.1)ᵀ) e.2 = (Z e)ᵀ := by
    rw [arcRootWord_relative (hx u).1,mpow_transpose (indexRelative_pos (hx u).1 (hx e.1).1)]
  rw [arcRootWordTimed,arcRootWordTimed,funext h,arcRootWord_transpose hc,
    mpow_transpose (hx u).1,← transpose_mul,← transpose_mul,trace_transpose,
    ← Matrix.mul_assoc]

theorem arcRootWord_equal (hx : ∀ i, State (X i)) (u : Fin 2) (l : List (Fin 2)) :
    indexWordTrace (X u)ᵀ (fun j => (X j)ᵀ) l = indexWordTrace (X u) X l := by
  simp only [indexWordTrace,arcRootWord_relative (hx u).1,
    arcRootWord_transpose (arcRootWord_commute hx u),mpow_transpose (hx u).1]
  rw [← transpose_mul,← transpose_mul,trace_transpose,← Matrix.mul_assoc]

theorem arcRootWord_pair (hr : R.PosDef) (A B : Sq I) :
    meanPair Rᵀ Aᵀ Bᵀ = meanPair R A B := by
  rw [meanPair,meanPair,mpow_transpose hr,← transpose_mul,← transpose_mul,
    ← transpose_mul,trace_transpose,trace_mul_comm B]
  simp only [Matrix.mul_assoc]

end QuantumCommon
