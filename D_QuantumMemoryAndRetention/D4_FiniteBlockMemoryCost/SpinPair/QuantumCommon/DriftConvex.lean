import QuantumCommon.DriftSmooth

noncomputable section
namespace QuantumCommon
open Real

variable {G D H P Q : ℝ → ℝ → ℝ → ℝ} {V r R ε : ℝ}

theorem driftContinuous.bounded (h : driftContinuous P V r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t f z, |t-V| ≤ δ → |f-V| ≤ δ → |z-r| ≤ δ →
      |P t f z| ≤ 1+|P V V r| := by
  obtain ⟨δ,hδ,hb⟩ := h.box zero_lt_one
  refine ⟨δ,hδ,fun t f z ht hf hz => ?_⟩
  have hs := hb t f z ht hf hz
  have he := abs_add_le (P t f z - P V V r) (P V V r)
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add hs.le le_rfl)

theorem DriftSmooth.model (h : DriftSmooth G D H P Q V r R)
    (hR : 0 < R) (hε : 0 < ε)
    (hg : ∀ z, |z-r| ≤ R → ε*(z-r)^2 ≤ G V V z - G V V r) :
    ∃ δ μ M N : ℝ, 0 < δ ∧ δ ≤ R ∧ 0 < μ ∧ 0 < M ∧ 0 < N ∧
      DriftModel G D V r δ δ μ M N := by
  obtain ⟨he,h₀⟩ := h.contact hR hε hg
  obtain ⟨a,ha,h₁⟩ := h.contH.box (show 0 < ε/2 by positivity)
  obtain ⟨b,hb,h₂⟩ := h.contP.bounded
  obtain ⟨c,hc,h₃⟩ := h.contQ.bounded
  let δ := min R (min a (min b c))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ R ∧ δ ≤ a ∧ δ ≤ b ∧ δ ≤ c := by
    simpa only [le_min_iff] using (show δ ≤ min R (min a (min b c)) from le_rfl)
  obtain ⟨hr,hx,hy,hz⟩ := hd
  refine ⟨δ,ε/2,max (1+|P V V r|) (1+|Q V V r|),H V V r+ε/2,
    hδ,hr,by positivity,by positivity,by linarith,⟨⟨he,?_,?_,?_⟩,?_,?_⟩⟩
  · intro t f z ht hf hu
    have h' := abs_lt.mp (h₁ t f z (ht.trans hx) (hf.trans hx) (hu.trans hx))
    exact ⟨_,h.vertical _ _ _ (ht.trans hr) (hf.trans hr) (hu.trans hr),by linarith⟩
  · intro t f z ht hf hu
    exact ⟨_,h.first _ _ _ (ht.trans hr) (hf.trans hr) (hu.trans hr),
      (h₂ _ _ _ (ht.trans hy) (hf.trans hy) (hu.trans hy)).trans (le_max_left _ _)⟩
  · intro t f z ht hf hu
    exact ⟨_,h.second _ _ _ (ht.trans hr) (hf.trans hr) (hu.trans hr),
      (h₃ _ _ _ (ht.trans hz) (hf.trans hz) (hu.trans hz)).trans (le_max_right _ _)⟩
  · intro t f z ht hf hu
    exact h.gradient _ _ _ (ht.trans hr) (hf.trans hr) (hu.trans hr)
  · intro t f z ht hf hu
    have h' := abs_lt.mp (h₁ t f z (ht.trans hx) (hf.trans hx) (hu.trans hx))
    exact ⟨_,h.vertical _ _ _ (ht.trans hr) (hf.trans hr) (hu.trans hr),by linarith⟩

end QuantumCommon
