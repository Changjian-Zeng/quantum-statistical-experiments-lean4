import SpliceCenter

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

def current (Z : Matrix I I ℂ) (w : J → ℝ) (D : J → J → Matrix I I ℂ) (k : J) : ℂ :=
  ∑ l, (w k * (Z * D k l).trace - w l * (Z * D l k).trace)

omit [DecidableEq I] [DecidableEq J] in
theorem current_sum (Z : Matrix I I ℂ) (w : J → ℝ) (D : J → J → Matrix I I ℂ) :
    ∑ k, current Z w D k = 0 := by
  simp only [current,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,sub_self]

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem balanced_iff {D : J → J → Matrix I I ℂ} {A B : J → J → Matrix O O ℂ}
    (p : ∀ j k, Piece X Y (D j k) (A j k) (B j k)) (w : J → ℝ) :
    (Balanced X w D A ↔ ∀ j, current X w D j = 0) ∧
    (Balanced Y w D B ↔ ∀ j, current Y w D j = 0) := by
  simp only [Balanced,incoming,Matrix.trace_sum,Matrix.trace_smul,Complex.real_smul,
    fun j k => (p j k).mass.1,fun j k => (p j k).mass.2,current,emission,
    Finset.sum_sub_distrib,Matrix.mul_sum,Finset.mul_sum,sub_eq_zero]
  constructor <;> apply forall_congr' <;> intro k <;> exact eq_comm

def flux (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (t : Fin (n+1)) : ℂ :=
  ∑ j, if j ≤ t then current Z w D j else 0

omit [DecidableEq I] in
theorem flux_zero {Z : Matrix I I ℂ} {w : Fin (n+1) → ℝ}
    {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
    (h : ∀ t : Fin n, flux Z w D t.castSucc = 0) :
    ∀ j, current Z w D j = 0 := by
  have z (j : Fin (n+1)) : flux Z w D j = 0 := by
    refine Fin.lastCases ?_ h j
    simpa [flux,Fin.le_last] using current_sum Z w D
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have g := z j
    unfold flux at g
    rw [Fintype.sum_eq_single j] at g
    · simpa using g
    intro k hk
    split
    · exact ih k (lt_of_le_of_ne ‹_› hk)
    rfl

omit [DecidableEq I] in
theorem flux_expand (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (t : Fin (n+1)) :
    flux Z w D t =
      ∑ j, ∑ k, ((if j ≤ t then w j * (Z * D j k).trace else 0) -
        (if k ≤ t then w j * (Z * D j k).trace else 0)) := by
  simp only [flux,current,← Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun j k => if k ≤ t then (w j : ℂ) * (Z * D j k).trace else 0)]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

omit [DecidableEq I] in
theorem flux_add (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (D P : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (t : Fin (n+1)) :
    flux Z w (fun j k => D j k + P j k) t = flux Z w D t + flux Z w P t := by
  unfold flux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · unfold current
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.mul_add,trace_add,mul_add]
      ring
  simp

end FlagSplice
