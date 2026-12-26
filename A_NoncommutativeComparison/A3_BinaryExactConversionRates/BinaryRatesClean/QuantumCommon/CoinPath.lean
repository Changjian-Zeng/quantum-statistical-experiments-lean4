import QuantumCommon.EdgeConnected
import QuantumCommon.SingularPairContinuous
import QuantumCommon.CoinCuts

namespace QuantumCommon
open QCert BlockDiagMemory Finset
set_option maxHeartbeats 1400000

theorem coin_path {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ s, 0 ≤ w s)
    {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) {z : ℝ}
    (hz : z ∈ Set.uIcc (bernMinimum w (0,1-r)) (bernMinimum w (r,1))) :
    ∃ p ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1,
      bernMinimum (fun _ => 1) p = r ∧ bernMinimum w p = z := by
  refine bern_intermediate (bern_continuous continuous_const fun _ => zero_le_one)
    (bern_continuous hw hn) ?_ (fun _ hp => (bit_shape_sides hp).2) ?_ ?_ h hz
  · intro p hp
    rw [bern_root hp hp]
    exact self_root (bern_state hp).1 (bern_state hp).2
  · intro q hq
    have hq' : 1-q ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩
    simpa only [sub_sub_cancel] using (bit_shape_sides hq').1
  · intro p q t hp hpq hqt ht
    have h₁ : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp,hpq.trans (hqt.trans ht)⟩
    have h₂ : q ∈ Set.Icc (0:ℝ) 1 := ⟨hp.trans hpq,hqt.trans ht⟩
    have h₃ : t ∈ Set.Icc (0:ℝ) 1 := ⟨hp.trans (hpq.trans hqt),ht⟩
    rw [bern_root h₁ h₃,bern_root h₁ h₂]
    exact bern_mono p q t hp hpq hqt ht

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {z : ℝ}

theorem coin_change (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (S : Finset ι) (j : ι) (hj : j ∉ S)
    (hl : rootCut x S ≤ z) (hu : z ≤ rootCut x (insert j S)) :
    ∃ u, coinOK x u ∧ coinCost u = z := by
  let u := coinCut x S
  let w (s : ℝ) := ∏ i ∈ univ.erase j, bitShape (u i) s
  have hw : Continuous w := continuous_finsetProd _ fun _ _ => bit_shape_cont _
  have hn (s : ℝ) : 0 ≤ w s := prod_nonneg fun _ _ => bit_shape_nn _ s
  have h₀ : Function.update u j (0,1-x j) = u := by
    have e : (0,1-x j) = u j := by simp [u,coinCut,hj]
    rw [e,Function.update_eq_self]
  have h₁ : Function.update u j (x j,1) = coinCut x (insert j S) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [coinCut]
    · simp [coinCut,u,hi]
  have e₀ : bernMinimum w (0,1-x j) = rootCut x S :=
    (coin_cost_split u j _).symm.trans (by rw [h₀]; exact coin_cut_cost h S)
  have e₁ : bernMinimum w (x j,1) = rootCut x (insert j S) := by
    rw [← coin_cut_cost h (insert j S),← h₁,coin_cost_split]
  have hz : z ∈ Set.uIcc (bernMinimum w (0,1-x j)) (bernMinimum w (x j,1)) := by
    rw [e₀,e₁,Set.uIcc_of_le (hl.trans hu)]
    exact ⟨hl,hu⟩
  obtain ⟨p,hp,hf,hg⟩ := coin_path hw hn (h j) hz
  refine ⟨Function.update u j p,?_,(coin_cost_split u j p).trans hg⟩
  intro i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self]
    exact ⟨hp,hf⟩
  · rw [Function.update_of_ne hi]
    exact coin_cut_ok h S i

theorem coin_interval (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hl : (∏ i, x i) ≤ z) (S : Finset ι) (hu : z ≤ rootCut x S) :
    ∃ u, coinOK x u ∧ coinCost u = z := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨coinCut x ∅,coin_cut_ok h ∅,(coin_cut_cost h ∅).trans (le_antisymm ?_ hu)⟩
    rw [rootCut,compl_empty]
    exact
      (min_le_right (∏ i ∈ (∅ : Finset ι), x i) (∏ i, x i)).trans hl
  | @insert j S hj ih =>
    rcases le_total z (rootCut x S) with h'|h'
    · exact ih h'
    · exact coin_change h S j hj h' hu

end QuantumCommon
