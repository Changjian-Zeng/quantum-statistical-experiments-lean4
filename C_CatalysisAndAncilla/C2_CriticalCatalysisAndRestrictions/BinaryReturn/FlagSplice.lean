import SpliceDelivery

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ}

def CloseFlow {J O : Type} [Fintype J] [Fintype O] (n : ℕ) (m : J → ℕ)
    (a : ℕ → ℝ) (A : Column J O) (c d ε : ℝ) (t : ℕ) :=
  |d * a (t+1) - c * a t - (flow n m a A t).re| < ε * (c * a t)

/-- Sampling at the receiving label makes both centered matrix equations exact.
The remaining scalar inequalities are independent from cut to cut. -/
theorem splice (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {J : Type} [Fintype J] {n : ℕ} {m : J → ℕ}
      {D : Column J I} {A W : Column J O} {a : ℕ → ℝ} {h r : ℝ},
      Table X Y h m D A W → (∀ k, 0 < a k) → 0 ≤ r →
      (∀ k ≤ n, (r+r) • (1 : Matrix I I ℂ) ≤ 1 - capacity n m a D k) →
      Delivery n m A U V → Delivery n m W V V →
      (∀ k < n, ∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ c*2 ≤ r ∧ d ≤ r ∧
        CloseFlow n m a A c d ε k ∧ CloseFlow n m (tilt a h) W c d ε k) →
      HasClassicalReturn X Y U V := by
  obtain ⟨E,p,q,pr⟩ := probe_exists hx hy ne tx ty
  obtain ⟨ε,he,g⟩ := central_return pr hx hy tx ty tu tv hv
  refine ⟨ε,he,?_⟩
  intro J fj n m D A W a h r T ha hr cap l b ok
  refine g (T.pieces ha) (fun k => ha k.val) (fun k => tilt_pos ha h k.val) hr ?_
    (l.exact ha) (b.exact (tilt_pos ha h)) ?_
  · intro k
    rw [row_eq]
    exact cap k (Nat.le_of_lt_succ k.isLt)
  intro k
  obtain ⟨c,d,w,x,y,z,s,t⟩ := ok k k.isLt
  refine ⟨c,d,w,x,y,z,?_,?_⟩
  · rw [near,(T.flows ha k.castSucc).1]
    exact s
  rw [near,(T.flows ha k.castSucc).2]
  exact t

#print axioms splice
#print axioms Sample.ahead_limit
#print axioms Sample.prior_limit

end FlagSplice
