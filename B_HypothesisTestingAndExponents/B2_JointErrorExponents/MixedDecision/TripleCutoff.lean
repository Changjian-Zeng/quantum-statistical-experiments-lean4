import Folded
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H]

def Excluded (X : Fin 3 → Mat H) (C η : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (V : Matrix (Fin n → H) J ℂ), Vᴴ * V = 1 → ∀ w : Fin 3 → ℝ,
    (∀ i, w i ≤ exp (η*n)) →
    ¬ ∀ i, High (copies X n i) V (w i) (exp (-(C+η)*n))

variable {X : Fin 3 → Mat H} {p : Fin 3 → H → ℝ} {U : Mat H} {C : ℝ}

theorem cutoff_at (c : Chart X p U) {r η : ℝ} (gap : overlapGap p r)
    (h : C + 2*η < r) : Excluded X C η := by
  intro n hn J _ _ _ V hi w hw hs
  have low := high_bound c hi (exp_pos _).le hw hs gap
  rw [← exp_add,Real.exp_le_exp] at low
  have neg := mul_lt_mul_of_pos_right h (show 0 < (n:ℝ) by exact_mod_cast hn)
  linarith

theorem cutoff_near (c : Chart X p U) (h : pairTilt p C) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ D ≤ C, Excluded X D η := by
  obtain ⟨r,hr,gap⟩ := strict_exponent c.positive c.distinct h
  filter_upwards [gt_mem_nhds (show 0 < (r-C)/2 by linarith)] with η he D d
  exact cutoff_at c gap (by linarith)

theorem commuting_triple (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ p U, Chart X p U ∧ ∃ C > 0, leastChernoff p C ∧ ∃ η > 0, ∀ D ≤ C, Excluded X D η := by
  obtain ⟨p,U,c⟩ := chart_exists hf hd hc
  obtain ⟨C,hC,least⟩ := least_exists c.positive c.total c.distinct
  refine ⟨p,U,c,C,hC,least,?_⟩
  exact ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and
    ((cutoff_near c least.1).filter_mono nhdsWithin_le_nhds)).exists

variable {I : Type} [Fintype I] {Y : I → Mat H}

def compatible (Y : I → Mat H) (s : Fin 3 → I) :=
  Function.Injective s ∧ ∀ i j, Commute (Y (s i)) (Y (s j))

def localBound (Y : I → Mat H) (C : ℝ) :=
  ∀ s : Fin 3 → I, compatible Y s →
    ∃ p U, Chart (Y ∘ s) p U ∧ pairTilt p C

theorem uniform_cutoff (hb : localBound Y C) :
    ∃ η > 0, ∀ s : Fin 3 → I, compatible Y s → Excluded (Y ∘ s) C η := by
  classical
  have h : ∀ᶠ η in 𝓝 (0:ℝ), ∀ s : Fin 3 → I, compatible Y s → Excluded (Y ∘ s) C η := by
    rw [eventually_all]
    intro s
    by_cases hs : compatible Y s
    · obtain ⟨p,U,c,t⟩ := hb s hs
      filter_upwards [cutoff_near c t] with η hη _
      exact hη C le_rfl
    exact Eventually.of_forall fun _ he => False.elim (hs he)
  exact ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

end MultipleDecisions
