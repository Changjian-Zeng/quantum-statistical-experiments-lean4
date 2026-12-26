import ColumnSigns

noncomputable section
namespace AngleColumn
open Filter Real AngleContact AngleCenter AngleNormalize
open scoped Topology
set_option maxHeartbeats 1800000

theorem uniform :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∃ d > 0, ∀ {θ : ℝ}, 0 < θ → θ < π/2 →
    ∀ {K : Set AngleBridge.Param}, IsCompact K →
    (∀ p ∈ K, Interior p.1 p.2.1 p.2.2.1) →
    (∀ p ∈ K, p.2.2.2 ∈ Set.Icc (-ρ) M) →
    ∃ τ > 0, ∀ c s r H y t : ℝ, 0 < t → t < τ → y ∈ Set.Icc (0:ℝ) 1 →
      H*q c s r*t^3 = 1 → (c,s,r,AngleShift.arg c s r y H t) ∈ K →
      d < column c s r H y t θ 0 ∧ AngleLogTilt.Signs (column c s r H y t θ) d := by
  obtain ⟨ρ,hρ,f⟩ := signs
  refine ⟨ρ,hρ,fun M hm => ?_⟩
  obtain ⟨d,hd,g⟩ := f M hm
  refine ⟨d,hd,?_⟩
  intro θ ha hb K hk hK hA
  by_contra! h
  obtain ⟨u,_,hu,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose c s r H y t pos small bounded eq mem bad using fun n => h (u n) (hu n)
  let p := fun n => (c n,s n,r n,AngleShift.arg (c n) (s n) (r n) (y n) (H n) (t n))
  obtain ⟨v,hv,φ,hφ,hp⟩ := hk.tendsto_subseq (x := p) mem
  have ht : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n => (pos n).le) (fun n => (small n).le) h0
  have w := g v.2.2.2 (hA v hv) (y := fun n => y (φ n)) (H := fun n => H (φ n))
    ha hb (hK v hv) (fun n => hK (p (φ n)) (mem (φ n))) hp.fst_nhds hp.snd_nhds.fst_nhds
    hp.snd_nhds.snd_nhds.fst_nhds (ht.comp hφ.tendsto_atTop)
    (fun n => pos (φ n)) (fun n => eq (φ n)) (fun n => bounded (φ n)) hp.snd_nhds.snd_nhds.snd_nhds
  obtain ⟨n,h₁,h₂⟩ := w.2.exists
  exact bad (φ n) h₁ h₂

end AngleColumn
