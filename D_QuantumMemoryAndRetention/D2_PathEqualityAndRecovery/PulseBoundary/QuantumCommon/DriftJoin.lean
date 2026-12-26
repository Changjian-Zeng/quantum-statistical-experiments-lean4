import QuantumCommon.DriftSandwich

noncomputable section
namespace QuantumCommon
open Real

variable {G D H P Q : ℝ → ℝ → ℝ → ℝ} {V r R ε l u ρ δ μ M N w t f : ℝ}

theorem driftSandwich.base (h : driftSandwich G V r ε l u)
    (hε : 0 < ε) (hz : |t-r| < ε) :
    l*(t-r)^2 ≤ G V V t - G V V r := by
  have h₀ := h 0 r V V le_rfl (by simpa) (by simp) (by simp) (by simp) (by simp)
  have h₁ := h 0 t V V le_rfl (by simpa) (by simp) (by simp) (by simp) (by simp)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at h₀
  rw [le_antisymm h₀.2 h₀.1,sub_zero]
  simpa using h₁.1

theorem DriftSmooth.shrink (h : DriftSmooth G D H P Q V r R) (he : ε ≤ R) :
    DriftSmooth G D H P Q V r ε :=
  ⟨fun _ _ _ a b c => h.gradient _ _ _ (a.trans he) (b.trans he) (c.trans he),
   fun _ _ _ a b c => h.vertical _ _ _ (a.trans he) (b.trans he) (c.trans he),
   fun _ _ _ a b c => h.first _ _ _ (a.trans he) (b.trans he) (c.trans he),
   fun _ _ _ a b c => h.second _ _ _ (a.trans he) (b.trans he) (c.trans he),
   h.contH,h.contP,h.contQ⟩

theorem DriftModel.height (h : DriftModel G D V r δ δ μ M N)
    (hs : driftSandwich G V r ε l u)
    (hw : 0 < w) (hd : 4*(1/w^2) ≤ δ) (he : 1/w^2 + δ < ε)
    (hμ : 0 ≤ μ) (hl : 0 ≤ l)
    (ht : stripZone V w t) (hf : stripZone V w f)
    {x : ℝ} (hx : |x-r| ≤ δ) (hroot : D t f x = 0) :
    l/w^2 ≤ G t f x ∧ G t f x ≤ u/w^2 := by
  have hd' : 0 ≤ δ := (abs_nonneg _).trans hx
  have h₁ := hs (1/w^2) x t f (by positivity) (by linarith only [hx,he]) ht.1 ht.2 hf.1 hf.2
  have h₂ := hs (1/w^2) r t f (by positivity) (by rw [sub_self,abs_zero]; linarith)
    ht.1 ht.2 hf.1 hf.2
  have h₃ := h.growth ((drift_zone hw ht).trans hd) ((drift_zone hw hf).trans hd)
    hx (show |r-r| ≤ δ by simpa using hd') hroot
  have h₄ : G t f x ≤ G t f r := sub_nonneg.mp (le_trans (by positivity) h₃.1)
  constructor
  · rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hl).trans h₁.1
  · refine h₄.trans (h₂.2.trans_eq ?_)
    rw [sub_self]
    ring

end QuantumCommon
