import NcPathBound

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
variable {T : Type} [Preorder T] {n k : ℕ} {a ε s : ℝ}
    {γ : T → ℝ} {b t z : T}

theorem path_hcost [Nonempty D] [Fintype T]
    (c : ChoiceData T D h a ε γ b s) (ha : 0 < a) (ht : Fintype.card T ≤ h) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ {U Q : Type} [Fintype U] [DecidableEq U] [Fintype Q]
      [DecidableEq Q] {l g : ℕ} {δ ρ : ℝ}, 0 ≤ δ → δ ≤ ρ → ρ ≤ s →
      (l:ℝ) ≤ m*δ → (g:ℝ) ≤ m*ρ → l ≤ g →
      ∀ (z : T) (f : PathFrame D U Q) (A : Super m D Unit Unit),
      PathForm D m l g γ z A →
      Nu (FloorRate (U ⊕ Q) (γ z)) (PathDown l f A) ≤ exp (a*m/4) := by
  filter_upwards [choice_path_exp h ha (show 0 < (6:ℝ)^h by positivity)] with m hm
  intro U Q _ _ _ _ l g δ ρ hd hq hr hl hg ho z f A p
  exact (path_root_exp c ha ((path_rank_le z).trans ht) hd hq hr hl hg ho f p).trans hm

theorem path_report_cost [Nonempty D] [Fintype T]
    (c : ChoiceData T D h a ε γ b s) (ha : 0 < a) (ht : Fintype.card T ≤ h) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ {U Q ι κ : Type} [Fintype U] [DecidableEq U] [Fintype Q]
      [DecidableEq Q] {l g : ℕ} {δ ρ : ℝ}, 0 ≤ δ → δ ≤ ρ → ρ ≤ s →
      (l:ℝ) ≤ m*δ → (g:ℝ) ≤ m*ρ → l ≤ g →
      ∀ (z : T) (f : PathFrame D U Q) (p : ι → κ → ℝ) (A : ι → κ → Super m D Unit Unit),
      (∀ i j, 0 < p i j → PathForm D m l g γ z (A i j)) →
      ∀ i j, 0 < p i j →
        Nu (FloorRate (U ⊕ Q) (γ z)) (PathDown l f (A i j)) ≤ exp (a*m/4) := by
  filter_upwards [path_hcost c ha ht] with m hm
  intro U Q ι κ _ _ _ _ l g δ ρ hd hq hr hl hg ho z f p A hp i j hij
  exact hm hd hq hr hl hg ho z f _ (hp i j hij)

end NoncommutingTargetRates
