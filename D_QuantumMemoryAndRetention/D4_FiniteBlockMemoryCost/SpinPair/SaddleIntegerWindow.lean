import SaddleIntegerBound

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Index Parameters forward)
set_option maxHeartbeats 1650000

def Data.root (p : Data) (r : ℝ) : AngleBridge.Param := (p.c,p.s,r,0)

structure Accuracy (δ θ B : ℝ) (K : Set AngleBridge.Param) : Prop where
  positive : 0 < B
  bound : ∀ (p : Data) (r : ℝ), Near δ p r → p.root r ∈ K →
    ∀ z : Index, ‖p.place z‖ < δ → p.accurate z θ B

theorem compact_integer {θ : ℝ} (ha : 0 < θ) (hb : θ ≤ π/4)
    {K : Set AngleBridge.Param} (hk : IsCompact K)
    (hi : ∀ v ∈ K, Interior v.1 v.2.1 v.2.2.1) :
    ∃ δ > 0, Accuracy δ θ δ⁻¹ K := by
  by_contra! no
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have bad (n : ℕ) : ∃ (p : Data) (r : ℝ), Near (u n) p r ∧ p.root r ∈ K ∧
      ∃ z : Index, ‖p.place z‖ < u n ∧ ¬p.accurate z θ (u n)⁻¹ := by
    by_contra! h
    exact no _ (hu n) ⟨inv_pos.mpr (hu n),h⟩
  choose p r hnear mem z small fail using bad
  obtain ⟨v,hv,φ,hφ,ht⟩ := hk.tendsto_subseq (x := fun n => (p n).root (r n)) mem
  have x : Tendsto (fun n => (p n).place (z n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le) h0
  obtain ⟨_,h⟩ := origin (p := p ∘ φ) (r := r ∘ φ) ha hb (hi v hv)
    ht.fst_nhds ht.snd_nhds.fst_nhds ht.snd_nhds.snd_nhds.fst_nhds
    (h0.comp hφ.tendsto_atTop) (fun n => hu (φ n)) (fun n => hnear (φ n))
  obtain ⟨B,hB,g⟩ := h.accurate (z := z ∘ φ) (x.comp hφ.tendsto_atTop)
  have a := (h0.comp hφ.tendsto_atTop).eventually_lt_const (inv_pos.mpr hB)
  obtain ⟨n,h₁,h₂⟩ := (g.and a).exists
  apply fail (φ n)
  refine ⟨h₁.1,h₁.2.1,h₁.2.2.trans ?_⟩
  exact div_le_div_of_nonneg_right (by
    have t := one_div_le_one_div_of_le (hu (φ n)) h₂.le
    simpa only [one_div,inv_inv] using t) (pow_nonneg (p (φ n)).large.le _)

variable {δ η θ : ℝ} {K T : Set Parameters}

theorem Window.mono (h : Window δ θ K T) (hp : 0 < η) (hle : η ≤ δ) :
    Window η θ K T := by
  refine ⟨hp,h.low,h.high,h.inside,?_,?_⟩
  · intro p r pn
    have k := h.forward p r (pn.mono hle)
    exact ⟨k.signs,fun d e f z hz he =>
      (k.test d e f z (hz.trans_le hle) he).mono hle id⟩
  exact fun p r pn d e f z hz he =>
    (h.across p r (pn.mono hle) d e f z (hz.trans_le hle) he).mono hle id

structure Certified (δ θ B : ℝ) (K T : Set Parameters) : Prop where
  win : Window δ θ K T
  integer : Accuracy δ θ B (Prod.fst '' K)

theorem certified {θ : ℝ} (ha : 0 < θ) (hb : θ ≤ π/4)
    {K T : Set Parameters} (hk : IsCompact K) (ht : IsCompact T)
    (ok : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1)
    (ot : ∀ v ∈ T, Interior v.1.1 v.1.2.1 v.1.2.2.1)
    (sign : ∀ v ∈ K, forward v) : ∃ δ > 0, ∃ B > 0, Certified δ θ B K T := by
  obtain ⟨u,hu,f⟩ := windows ha hb hk ht ok ot sign
  have m : IsCompact (Prod.fst '' K) := hk.image continuous_fst
  obtain ⟨v,hv,j⟩ := compact_integer ha hb m (by rintro _ ⟨w,hw,rfl⟩; exact ok w hw)
  have t := min_le_right u v
  exact ⟨min u v,lt_min hu hv,v⁻¹,j.positive,f.mono (lt_min hu hv) (min_le_left _ _),
    j.positive,fun p r pn hp z hz => j.bound _ _ (pn.mono t) hp z (hz.trans_le t)⟩

end SaddleResponse

