import ArcComplete

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact Set
set_option maxHeartbeats 2200000

abbrev Parameters := AngleBridge.Param × Coord × Coord × Coord
def Node.params (p : Node) (d e f : Coord) : Parameters :=
  ((p.c,p.s,p.r,p.offset),d,e,f)

def admissible (ρ M : ℝ) (v : Parameters) : Prop :=
  Interior v.1.1 v.1.2.1 v.1.2.2.1 ∧ v.1.2.2.2 ∈ Icc (-ρ) M

def forward (v : Parameters) : Prop :=
  let b := slope v.1.1 v.1.2.1 v.1.2.2.1
  b v.2.1 < 0 ∧ b v.2.2.1 < 0 ∧ b v.2.2.2 < 0

def near (δ : ℝ) (p : Node) : Prop :=
  0 < p.t ∧ p.t < δ ∧ p.y ∈ Icc (0:ℝ) 1 ∧ p.H*q p.c p.s p.r*p.t^3 = 1

def controls (signed : Prop) (δ x : ℝ) : Prop :=
  δ * |x| < 1 ∧ (signed → δ < x)

def estimates (signed : Prop) (δ θ : ℝ) (p : Node) (d e f : Coord) : Prop :=
  p.regular θ 0 ∧ 0 < p.model θ 0 ∧
    controls signed δ (D (p.full θ) d 0) ∧
    controls signed δ (-D (D (p.full θ) d) e 0) ∧
    controls signed δ (-D (D (D (p.full θ) d) e) f 0)

theorem controls_of_limit {δ x : ℕ → ℝ} {X : ℝ} {signed : Prop}
    (h : Tendsto δ atTop (𝓝 0)) (g : Tendsto x atTop (𝓝 X)) (hp : signed → 0 < X) :
    ∀ᶠ n in atTop, controls signed (δ n) (x n) := by
  have a := h.mul g.abs
  rw [zero_mul] at a
  have b : ∀ᶠ n in atTop, signed → δ n < x n := by
    by_cases s : signed
    · filter_upwards [h.eventually_lt_const (half_pos (hp s)),
        g.eventually_const_lt (half_lt_self (hp s))] with n a b _
      exact a.trans b
    exact Eventually.of_forall fun _ hs => False.elim (s hs)
  exact (a.eventually_lt_const zero_lt_one).and b

theorem uniform :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∀ {θ : ℝ}, 0 < θ → θ < π/2 →
    ∀ {K : Set Parameters}, IsCompact K →
    (∀ v ∈ K, admissible ρ M v) →
    ∃ δ > 0, ∀ p : Node, ∀ d e f : Coord, near δ p → p.params d e f ∈ K →
      estimates (∀ v ∈ K, forward v) δ θ p d e f := by
  obtain ⟨ρ,hρ,g⟩ := AiryWindow.log_interval AiryEquation.solution
  refine ⟨ρ,hρ,?_⟩
  intro M hm θ ha hb K hk hK
  obtain ⟨c,hc,hs⟩ := g M hm
  by_contra! h
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose p d e f hnear mem bad using fun n => h (u n) (hu n)
  let w := fun n => (p n).params (d n) (e n) (f n)
  obtain ⟨v,hv,φ,hφ,ht⟩ := hk.tendsto_subseq (x := w) mem
  have tt : Tendsto (fun n => (p n).t) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hnear n).1.le) (fun n => (hnear n).2.1.le) h0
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
  obtain ⟨t₁,t₂,t₃⟩ := r.full_limits (hc.trans_le m) i k b
  have hδ := h0.comp hφ.tendsto_atTop
  have a₁ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₁ (fun z =>
    mul_pos_of_neg_of_neg (z v hv).1 px)
  have a₂ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₂.neg (fun z =>
    neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (z v hv).1 (z v hv).2.1) py))
  have a₃ := controls_of_limit (signed := ∀ v ∈ K, forward v) hδ t₃.neg (fun z =>
    neg_pos.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (z v hv).1 (z v hv).2.1) (z v hv).2.2) pz))
  obtain ⟨n,⟨h₁,h₂⟩,g₁,g₂,g₃⟩ :=
    ((r.regular (hc.trans_le m)).and (a₁.and (a₂.and a₃))).exists
  exact bad (φ n) ⟨h₁,h₂,g₁,g₂,g₃⟩

end ArcDifferential

