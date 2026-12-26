import SpliceProbe
import SpliceFlux

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


def wash (Z : Matrix I I ℂ) (V : Matrix O O ℂ) (A : J → J → Matrix O O ℂ)
    (L : J → J → Matrix I I ℂ) (j k : J) :=
  A j k + (Z * L j k).trace • V

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem deficit_wash (w : J → ℝ) (A : J → J → Matrix O O ℂ)
    (L : J → J → Matrix I I ℂ) (Z : Matrix I I ℂ) (T : Matrix O O ℂ) (k : J)
    (tv : V.trace = 1) :
    deficit w (wash Z V A L) T V k = deficit w A T V k := by
  have g : incoming w (wash Z V A L) k =
      incoming w A k + (∑ j, (w j : ℂ) * (Z * L j k).trace) • V := by
    simp only [incoming,wash,smul_add,Finset.sum_add_distrib,Finset.sum_smul,mul_smul,
      real_cast]
  rw [deficit,deficit,g,center,center,center,trace_add,trace_smul,tv,smul_eq_mul,
    mul_one,add_smul,add_sub_add_right_eq_sub]

theorem balanced_return {D L : J → J → Matrix I I ℂ} {A B : J → J → Matrix O O ℂ}
    {a b : J → ℝ} [Nonempty J]
    (P : ∀ j k, Piece X Y (D j k) (A j k) (B j k))
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef)
    (lp : ∀ j k, 0 ≤ L j k)
    (bx : ∀ k, current X a (fun j k => D j k + L j k) k = 0)
    (by' : ∀ k, current Y b (fun j k => D j k + L j k) k = 0)
    {p q d : ℝ} (pr : Probe X Y E p q)
    (cap : ∀ k, d • (1 : Matrix I I ℂ) ≤ 1 - ∑ j, (D k j + L k j))
    (first : ∀ k, 0 ≤ d • V + increase p q (deficit a A U V k) (deficit b B V V k))
    (second : ∀ k, 0 ≤ d • V + decrease p q (deficit a A U V k) (deficit b B V V k)) :
    HasClassicalReturn X Y U V := by
  have g (j k : J) :
      Piece X Y (D j k + L j k) (wash X V A L j k) (wash Y V B L j k) :=
    (P j k).add (Piece.reset (lp j k).posSemidef hv tv)
  apply finite_return g ha hb tx ty tu tv hv ((balanced_iff g a).1.mpr bx)
    ((balanced_iff g b).2.mpr by') pr cap
  · intro k
    rw [deficit_wash _ _ _ _ _ _ tv,deficit_wash _ _ _ _ _ _ tv]
    exact first k
  intro k
  rw [deficit_wash _ _ _ _ _ _ tv,deficit_wash _ _ _ _ _ _ tv]
  exact second k

end FlagSplice
