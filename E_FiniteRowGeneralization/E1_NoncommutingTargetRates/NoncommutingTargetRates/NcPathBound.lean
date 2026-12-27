import NcPathInduction

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
variable {T : Type} [Preorder T] {n k : ℕ} {a ε s : ℝ}
    {γ : T → ℝ} {b t z : T}

theorem path_limit_final (h m : ℕ) (ha : 0 < a) :
    PathLimit (exp (m * ChoiceGap h a)) h * exp (m * ChoiceGap h a) ≤
      6^h * exp (m * ((2*(h:ℝ)+3)*ChoiceGap h a)) := by
  dsimp only
  rw [mul_assoc,← exp_nat_mul,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  push_cast
  have hu : 0 < ChoiceGap h a := choice_gap_pos h ha
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hu.le]

theorem path_root [Nonempty D] [Fintype T] (v : PathWeights D m l g h γ z E)
    (hz : PathRank z ≤ h) (f : PathFrame D U Q) {A : Super m D Unit Unit}
    (p : PathForm D m l g γ z A) :
    Nu (FloorRate (U ⊕ Q) (γ z)) (PathDown l f A) ≤ PathLimit E h * E := by
  have hh := (path_induction v p (le_refl z) (k := 2) (by omega)).trans
    (path_limit_mono v.growth hz)
  have hd := v.down (k := 0) f A (by omega) hh
  have he : FloorRate (U ⊕ Q) (γ z) = PathWeight D (γ z) 0 := by
    dsimp only
    rw [f.card,pow_zero,one_mul]
  rw [he]
  exact hd

theorem path_root_exp [Nonempty D] [Fintype T] (c : ChoiceData T D h a ε γ b s)
    (ha : 0 < a) (hz : PathRank z ≤ h) {δ ρ : ℝ}
    (hd : 0 ≤ δ) (hq : δ ≤ ρ) (hr : ρ ≤ s)
    (hl : (l:ℝ) ≤ m*δ) (hg : (g:ℝ) ≤ m*ρ) (ho : l ≤ g)
    (f : PathFrame D U Q) {A : Super m D Unit Unit} (p : PathForm D m l g γ z A) :
    Nu (FloorRate (U ⊕ Q) (γ z)) (PathDown l f A) ≤
      6^h * exp (m * ((2*(h:ℝ)+3)*ChoiceGap h a)) :=
  (path_root (c.path ha hd hq hr hl hg ho z) hz f p).trans (path_limit_final h m ha)

theorem path_coefficients {ι κ : Type} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (p : ι → κ → ℝ) (ha : 0 ≤ a)
    (hq : ∑ i, |q i| ≤ 1 + 2*exp (-a*m))
    (hp : ∀ i, ∑ j, p i j ≤ exp (-a*m)) (h₀ : ∀ i j, 0 ≤ p i j) :
    (∑ i, |q i| ≤ 3) ∧ (∀ i, ∑ j, |p i j| ≤ 1) := by
  have he : exp (-a*m) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _))
  refine ⟨by linarith only [hq,he],fun i => ?_⟩
  simpa only [abs_of_nonneg (h₀ i _)] using (hp i).trans he

end NoncommutingTargetRates
