import SaddleApproach

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Parameters Coord Path D controls controls_of_limit forward)
set_option maxHeartbeats 1800000

def Data.params (p : Data) (r : ℝ) (d e f : Coord) : Parameters :=
  ((p.c,p.s,r,0),d,e,f)

def localBounds (signed : Prop) (δ θ : ℝ) (p : Data) (d e f x : Coord) : Prop :=
  p.regular θ x ∧ 0 < p.model θ x ∧
    controls signed δ (D (p.full θ) d x * p.mass) ∧
    controls signed δ (-D (D (p.full θ) d) e x) ∧
    controls signed δ (-(D (D (D (p.full θ) d) e) f x / p.mass))

theorem neighborhood {θ : ℝ} (ha : 0 < θ) (hb : θ ≤ π/4)
    {K : Set Parameters} (hk : IsCompact K)
    (hK : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1) :
    ∃ δ > 0, ∀ p : Data, ∀ r : ℝ, ∀ d e f x : Coord, Near δ p r → ‖x‖ < δ →
      p.params r d e f ∈ K → localBounds (∀ v ∈ K, forward v) δ θ p d e f x := by
  by_contra! h
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose p r d e f x hnear small mem bad using fun n => h (u n) (hu n)
  let w := fun n => (p n).params (r n) (d n) (e n) (f n)
  obtain ⟨v,hv,φ,hφ,ht⟩ := hk.tendsto_subseq (x := w) mem
  have offset : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le) h0
  have hx := offset.comp hφ.tendsto_atTop
  have hδ := h0.comp hφ.tendsto_atTop
  have h' := ht.fst_nhds
  have j := hK v hv
  obtain ⟨_,g⟩ := origin (p := p ∘ φ) (r := r ∘ φ) ha hb j h'.fst_nhds h'.snd_nhds.fst_nhds
    h'.snd_nhds.snd_nhds.fst_nhds hδ (fun n => hu (φ n)) (fun n => hnear (φ n))
  let i : Path atTop := ⟨d ∘ φ,v.2.1,ht.snd_nhds.fst_nhds⟩
  let k : Path atTop := ⟨e ∘ φ,v.2.2.1,ht.snd_nhds.snd_nhds.fst_nhds⟩
  let b : Path atTop := ⟨f ∘ φ,v.2.2.2,ht.snd_nhds.snd_nhds.snd_nhds⟩
  obtain ⟨t₁,t₂,t₃⟩ := g.local_full_limits hx i k b
  have q₀ := mul_pos (by norm_num : (0:ℝ)<2) (q_pos j)
  have a₁ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₁ (fun z =>
    div_pos (neg_pos.mpr (z v hv).1) q₀)
  have a₂ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₂.neg (fun z =>
    neg_pos.mpr (neg_neg_of_pos (mul_pos_of_neg_of_neg (z v hv).1 (z v hv).2.1)))
  have a₃ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₃.neg (fun z =>
    neg_pos.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (z v hv).1 (z v hv).2.1) (z v hv).2.2) q₀))
  obtain ⟨n,⟨h₁,h₂⟩,g₁,g₂,g₃⟩ :=
    ((g.local_regular hx).and (a₁.and (a₂.and a₃))).exists
  exact bad (φ n) ⟨h₁,h₂,g₁,g₂,g₃⟩

end SaddleResponse

