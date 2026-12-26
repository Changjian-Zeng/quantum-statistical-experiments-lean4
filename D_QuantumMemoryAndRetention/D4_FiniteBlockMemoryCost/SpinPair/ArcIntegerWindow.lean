import ArcIntegerBound

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact Set
set_option maxHeartbeats 1800000

def Node.root (p : Node) : AngleBridge.Param := (p.c,p.s,p.r,p.offset)

structure Accuracy (δ θ B : ℝ) (K : Set AngleBridge.Param) : Prop where
  positive : 0 < B
  bound : ∀ p : Node, near δ p → p.root ∈ K →
    ∀ z : Index, ‖z.place p‖ < δ → z.accurate p θ B

theorem compact_integer {θ : ℝ} (ha : 0 < θ) (hb : θ < π/2)
    {K : Set AngleBridge.Param} (hk : IsCompact K)
    (hi : ∀ v ∈ K, Interior v.1 v.2.1 v.2.2.1)
    (hA : ∀ v ∈ K, 0 < AiryEquation.value v.2.2.2) :
    ∃ δ > 0, Accuracy δ θ δ⁻¹ K := by
  by_contra! no
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have bad (n : ℕ) : ∃ p : Node, near (u n) p ∧ p.root ∈ K ∧
      ∃ z : Index, ‖z.place p‖ < u n ∧ ¬z.accurate p θ (u n)⁻¹ := by
    by_contra! h
    exact no _ (hu n) ⟨inv_pos.mpr (hu n),h⟩
  choose p hnear mem z small fail using bad
  obtain ⟨v,hv,φ,hφ,ht⟩ := hk.tendsto_subseq (x := fun n => (p n).root) mem
  have tt : Tendsto (fun n => (p n).t) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hnear n).1.le) (fun n => (hnear n).2.1.le) h0
  have x : Tendsto (fun n => (z n).place (p n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (small n).le) h0
  have r : Regime atTop (fun n => p (φ n)) v.1 v.2.1 v.2.2.1 v.2.2.2 θ :=
    ⟨ha,hb,hi _ hv,fun n => hi _ (mem (φ n)),ht.fst_nhds,ht.snd_nhds.fst_nhds,
      ht.snd_nhds.snd_nhds.fst_nhds,tt.comp hφ.tendsto_atTop,
      fun n => (hnear (φ n)).1,fun n => (hnear (φ n)).2.2.2,
      fun n => (hnear (φ n)).2.2.1,ht.snd_nhds.snd_nhds.snd_nhds⟩
  obtain ⟨B,hB,g⟩ := r.accurate (z := z ∘ φ) ⟨x.comp hφ.tendsto_atTop⟩ (hA _ hv)
  have a := (h0.comp hφ.tendsto_atTop).eventually_lt_const (inv_pos.mpr hB)
  obtain ⟨n,h₁,h₂⟩ := (g.and a).exists
  apply fail (φ n)
  refine ⟨h₁.1,h₁.2.1,h₁.2.2.trans ?_⟩
  exact div_le_div_of_nonneg_right (by
    have t := one_div_le_one_div_of_le (hu (φ n)) h₂.le
    simpa only [one_div,inv_inv] using t) (pow_nonneg (r.active n).size.le _)

variable {δ η θ : ℝ} {K T : Set Parameters}

theorem Window.mono (h : Window δ θ K T) (hp : 0 < η) (hle : η ≤ δ) :
    Window η θ K T := by
  refine ⟨hp,h.low,h.high,h.inside,?_,?_⟩
  · intro p pn
    have k := h.forward p (pn.mono hle)
    exact ⟨k.signs,fun d e f z hz he =>
      (k.test d e f z (hz.trans_le hle) he).mono hle id⟩
  exact fun p pn d e f z hz he =>
    (h.across p (pn.mono hle) d e f z (hz.trans_le hle) he).mono hle id

structure Certified (δ θ B : ℝ) (K T : Set Parameters) : Prop where
  win : Window δ θ K T
  integer : Accuracy δ θ B (Prod.fst '' K)

theorem certified :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∀ {θ : ℝ}, 0 < θ → θ < π/2 →
    ∀ {K T : Set Parameters}, IsCompact K → IsCompact T →
    (∀ v ∈ K, admissible ρ M v) → (∀ v ∈ T, admissible ρ M v) →
    (∀ v ∈ K, forward v) → ∃ δ > 0, ∃ B > 0, Certified δ θ B K T := by
  obtain ⟨ρ,hρ,g⟩ := windows
  obtain ⟨r,hr,h⟩ := AngleTransition.positive_range
  refine ⟨min ρ r,lt_min hρ hr,?_⟩
  intro M hm θ ha hb K T hk ht ok ot sign
  have lift {v : Parameters} (e : admissible (min ρ r) M v) : admissible ρ M v :=
    ⟨e.1,(neg_le_neg (min_le_left ρ r)).trans e.2.1,e.2.2⟩
  obtain ⟨u,hu,f⟩ := g M hm ha hb hk ht (fun a b => lift (ok a b))
    (fun a b => lift (ot a b)) sign
  have m : IsCompact (Prod.fst '' K) := hk.image continuous_fst
  have b : ∀ v ∈ Prod.fst '' K, 0 < AiryEquation.value v.2.2.2 := by
    rintro _ ⟨w,hw,rfl⟩
    exact h _ ((neg_le_neg (min_le_right ρ r)).trans (ok w hw).2.1)
  obtain ⟨v,hv,j⟩ := compact_integer ha hb m
    (by rintro _ ⟨w,hw,rfl⟩; exact (ok w hw).1) b
  have t := min_le_right u v
  exact ⟨min u v,lt_min hu hv,v⁻¹,j.positive,f.mono (lt_min hu hv) (min_le_left _ _),
    j.positive,fun p pn hp z hz => j.bound _ (pn.mono t) hp z (hz.trans_le t)⟩

end ArcDifferential

