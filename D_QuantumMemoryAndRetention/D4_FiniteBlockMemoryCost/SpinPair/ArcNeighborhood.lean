import ArcTransport

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact Set
set_option maxHeartbeats 2200000

def localBounds (signed : Prop) (δ θ : ℝ) (p : Node) (d e f x : Coord) : Prop :=
  p.regular θ x ∧ 0 < p.model θ x ∧
    controls signed δ (D (p.full θ) d x) ∧
    controls signed δ (-D (D (p.full θ) d) e x) ∧
    controls signed δ (-D (D (D (p.full θ) d) e) f x)

theorem neighborhood :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∀ {θ : ℝ}, 0 < θ → θ < π/2 →
    ∀ {K : Set Parameters}, IsCompact K →
    (∀ v ∈ K, admissible ρ M v) →
    ∃ δ > 0, ∀ p : Node, ∀ d e f x : Coord, near δ p → ‖x‖ < δ → p.params d e f ∈ K →
      localBounds (∀ v ∈ K, forward v) δ θ p d e f x := by
  obtain ⟨ρ,hρ,g⟩ := AiryWindow.log_interval AiryEquation.solution
  refine ⟨ρ,hρ,?_⟩
  intro M hm θ ha hb K hk hK
  obtain ⟨c,hc,hs⟩ := g M hm
  by_contra! h
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose p d e f x hnear small mem bad using fun n => h (u n) (hu n)
  let w := fun n => (p n).params (d n) (e n) (f n)
  obtain ⟨v,hv,φ,hφ,ht⟩ := hk.tendsto_subseq (x := w) mem
  have tt : Tendsto (fun n => (p n).t) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hnear n).1.le) (fun n => (hnear n).2.1.le) h0
  have offset : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le) h0
  have hx := offset.comp hφ.tendsto_atTop
  have h' := ht.fst_nhds
  have j := hK v hv
  have r : Regime atTop (fun n => p (φ n)) v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 θ :=
    ⟨ha,hb,j.1,fun n => (hK (w (φ n)) (mem (φ n))).1,
      h'.fst_nhds,h'.snd_nhds.fst_nhds,h'.snd_nhds.snd_nhds.fst_nhds,
      tt.comp hφ.tendsto_atTop,fun n => (hnear (φ n)).1,fun n => (hnear (φ n)).2.2.2,
      fun n => (hnear (φ n)).2.2.1,h'.snd_nhds.snd_nhds.snd_nhds⟩
  obtain ⟨m,dx,dy,dz⟩ := hs _ j.2
  have px : deriv airyLog v.1.2.2.2 < 0 := dx.trans_lt (neg_neg_of_pos hc)
  have py : deriv (deriv airyLog) v.1.2.2.2 < 0 := dy.trans_lt (neg_neg_of_pos hc)
  have pz : 0 < deriv (deriv (deriv airyLog)) v.1.2.2.2 := hc.trans_le dz
  let i : Path atTop := ⟨d ∘ φ,v.2.1,ht.snd_nhds.fst_nhds⟩
  let k : Path atTop := ⟨e ∘ φ,v.2.2.1,ht.snd_nhds.snd_nhds.fst_nhds⟩
  let b : Path atTop := ⟨f ∘ φ,v.2.2.2,ht.snd_nhds.snd_nhds.snd_nhds⟩
  obtain ⟨t₁,t₂,t₃⟩ := r.local_full_limits hx (hc.trans_le m) i k b
  have hδ := h0.comp hφ.tendsto_atTop
  have a₁ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₁ (fun z =>
    mul_pos_of_neg_of_neg (z v hv).1 px)
  have a₂ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₂.neg (fun z =>
    neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (z v hv).1 (z v hv).2.1) py))
  have a₃ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₃.neg (fun z =>
    neg_pos.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (z v hv).1 (z v hv).2.1) (z v hv).2.2) pz))
  obtain ⟨n,⟨h₁,h₂⟩,g₁,g₂,g₃⟩ :=
    ((r.local_regular hx (hc.trans_le m)).and (a₁.and (a₂.and a₃))).exists
  exact bad (φ n) ⟨h₁,h₂,g₁,g₂,g₃⟩

end ArcDifferential
