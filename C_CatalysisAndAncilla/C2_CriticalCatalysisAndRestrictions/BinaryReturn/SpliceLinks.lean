import SpliceEdge
import SpliceReset

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

def link (X Y : Matrix I I ℂ) (a b : Fin (n+1) → ℝ)
    (D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (r : ℝ) (t : Fin n) :=
  ∃ F G : Matrix I I ℂ, 0 ≤ F ∧ 0 ≤ G ∧ F ≤ r • (1 : Matrix I I ℂ) ∧
    G ≤ r • (1 : Matrix I I ℂ) ∧
    flux X a D t.castSucc + (a t.castSucc * (X*F).trace - a t.succ * (X*G).trace) = 0 ∧
    flux Y b D t.castSucc + (b t.castSucc * (Y*F).trace - b t.succ * (Y*G).trace) = 0

theorem linked_return {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
    {A B : Fin (n+1) → Fin (n+1) → Matrix O O ℂ} {a b : Fin (n+1) → ℝ}
    (P : ∀ j k, Piece X Y (D j k) (A j k) (B j k))
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef)
    {p q d r : ℝ} (pr : Probe X Y E p q) (hr : 0 ≤ r)
    (cap : ∀ k, (d+r+r) • (1 : Matrix I I ℂ) ≤ 1 - ∑ j, D k j)
    (first : ∀ k, 0 ≤ d • V + increase p q (deficit a A U V k) (deficit b B V V k))
    (second : ∀ k, 0 ≤ d • V + decrease p q (deficit a A U V k) (deficit b B V V k))
    (links : ∀ t, link X Y a b D r t) :
    HasClassicalReturn X Y U V := by
  unfold link at links
  choose F G hp hq uf ug ax ay using links
  apply balanced_return P ha hb tx ty tu tv hv (ladder_pos hp hq) _ _ pr _ first second
  · apply flux_zero
    intro t
    rw [flux_add,flux_ladder]
    exact ax t
  · apply flux_zero
    intro t
    rw [flux_add,flux_ladder]
    exact ay t
  intro k
  have l := ladder_cap (smul_nonneg hr (zero_le_one : (0 : Matrix I I ℂ) ≤ 1)) uf ug k
  have c := cap k
  rw [add_smul,add_smul,add_assoc] at c
  rw [Finset.sum_add_distrib,← sub_sub,le_sub_iff_add_le]
  exact (add_le_add_right l _).trans c

end FlagSplice
