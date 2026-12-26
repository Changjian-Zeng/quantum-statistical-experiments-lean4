import QuantumCommon.EdgeConnectedFiber

/-! A connected level set in the triangular Bernoulli parameter space.
The level may contain vertical plateaus or lie on the boundary. -/
namespace QuantumCommon
open Set

theorem bern_intermediate {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    (hg : ContinuousOn g (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ p ∈ Icc (0:ℝ) 1, f (p,p) = 1)
    (hr : ∀ p ∈ Icc (0:ℝ) 1, f (p,1) = p)
    (hl : ∀ q ∈ Icc (0:ℝ) 1, f (0,q) = 1-q)
    (hm : ∀ p q t : ℝ, 0 ≤ p → p ≤ q → q ≤ t → t ≤ 1 → f (p,t) ≤ f (p,q))
    {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) {z : ℝ}
    (hz : z ∈ uIcc (g (0,1-r)) (g (r,1))) :
    ∃ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, f p = r ∧ g p = z := by
  let C := (Icc (0:ℝ) r ×ˢ Icc (0:ℝ) 1) ∩ {u : ℝ × ℝ | u.1 ≤ u.2}
  let K := C ∩ f ⁻¹' {r}
  have hsub : C ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 :=
    fun _ hu => ⟨⟨hu.1.1.1,hu.1.1.2.trans h.2⟩,hu.1.2⟩
  have hc : IsCompact C := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)
  have hk : IsCompact K := compact_continuous_cut hc (hf.mono hsub) isClosed_singleton
  have hproj : Prod.fst '' K = Icc (0:ℝ) r := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu.1.1.1
    · intro hp
      have hp' : p ∈ Icc (0:ℝ) 1 := ⟨hp.1,hp.2.trans h.2⟩
      have hfp : ContinuousOn (fun q => f (p,q)) (Icc p 1) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hq => ⟨hp',hp.1.trans hq.1,hq.2⟩)
      have hi : r ∈ Icc (f (p,1)) (f (p,p)) := by
        rw [hr p hp',hd p hp']
        exact ⟨hp.2,h.2⟩
      obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hp'.2 hfp hi
      exact ⟨(p,q),⟨⟨⟨hp,hp.1.trans hq.1,hq.2⟩,hq.1⟩,he⟩,rfl⟩
  have hv : ∀ p, IsPreconnected {q | (p,q) ∈ K} := by
    intro p
    apply Set.OrdConnected.isPreconnected
    constructor
    intro q hq t ht y hy
    change (p,q) ∈ K at hq
    change (p,t) ∈ K at ht
    have hy₀ := hq.1.1.2.1.trans hy.1
    have hy₁ := hy.2.trans ht.1.1.2.2
    have hpy : p ≤ y := le_trans hq.1.2 hy.1
    have heq : f (p,q) = r := hq.2
    have het : f (p,t) = r := ht.2
    exact ⟨⟨⟨hq.1.1.1,hy₀,hy₁⟩,hpy⟩,le_antisymm
      ((hm p q y hq.1.1.1.1 hq.1.2 hy.1 hy₁).trans_eq heq)
      (het.symm.le.trans (hm p y t hq.1.1.1.1 hpy hy.2 ht.1.1.2.2))⟩
  have hcon := compact_fiber_connected hk (by rw [hproj];exact isPreconnected_Icc) hv
  have hg' : ContinuousOn g K := hg.mono (fun _ hu => hsub hu.1)
  have hq : 1-r ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have he : f (0,1-r) = r := by rw [hl _ hq,sub_sub_cancel]
  have hL : (0,1-r) ∈ K := ⟨⟨⟨⟨le_rfl,h.1⟩,hq⟩,hq.1⟩,he⟩
  have hR : (r,1) ∈ K := ⟨⟨⟨⟨h.1,le_rfl⟩,zero_le_one,le_rfl⟩,h.2⟩,hr r h⟩
  have hz' : z ∈ g '' K := by
    rcases mem_uIcc.mp hz with e | e
    · exact hcon.intermediate_value hL hR hg' e
    · exact hcon.intermediate_value hR hL hg' e
  obtain ⟨p,hp,heq⟩ := hz'
  exact ⟨p,hsub hp.1,hp.2,heq⟩

end QuantumCommon
