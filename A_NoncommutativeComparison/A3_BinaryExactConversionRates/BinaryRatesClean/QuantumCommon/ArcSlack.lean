import QuantumCommon.ArcSlackSeries

/-! A positive second-order margin gives two simultaneous polynomial
bounds on the whole unit circle. Each trial is chosen once per radius. -/
namespace QuantumCommon
open Matrix QCert Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem arcSlack (H C F G D : Sq ι) (hh : H.IsHermitian) (hc : C.IsHermitian)
    (δ : ℝ) (hδ : 0 < δ) (f : ℝ → ℂ → Sq ι) (hf : ∀ t z, (f t z).IsHermitian)
    (he : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun x : ℝ × ℂ =>
      ((x.1:ℂ)^2)⁻¹ • (f x.1 x.2 - indexDegree_series x.1
        (H + x.2 • D + (x.2 • D)ᴴ)
        (C + x.2 • F + (x.2 • F)ᴴ + x.2^2 • G + (x.2^2 • G)ᴴ)))
      (𝓝[>] (0:ℝ) ×ˢ 𝓝[{w : ℂ | ‖w‖ = 1}] z) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let L := indexDegree_series t H (C - Dᴴ * D - (δ:ℂ) • 1)
      let U := indexDegree_series t H (C - Dᴴ * D + (δ:ℂ) • 1)
      L.PosSemidef ∧ U.PosSemidef ∧ ∃ P Q : ι → ι → Polynomial ℂ,
        indexDegree_evalMat P 0 = 1 ∧ indexDegree_evalMat Q 0 = 1 ∧
          ∀ z : ℂ, ‖z‖ = 1 →
            (f t z - (indexDegree_evalMat P z)ᴴ * L * indexDegree_evalMat P z).PosSemidef ∧
            (U - (indexDegree_evalMat Q z)ᴴ * f t z * indexDegree_evalMat Q z).PosSemidef := by
  let B := C - Dᴴ * D
  let A : Sq ι := (δ:ℂ) • 1
  let p (z : ℂ) := z • D
  let b (z : ℂ) := z • (F - H * D) + z^2 • G
  let W (z : ℂ) := H + p z + (p z)ᴴ
  let V (z : ℂ) := C + z • F + (z • F)ᴴ + z^2 • G + (z^2 • G)ᴴ
  have hB : B.IsHermitian := hc.sub (by simp [IsHermitian])
  have hA : A.IsHermitian := by simp [A,IsHermitian]
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ = 1 →
      let P := indexDegree_series t (p z) (b z)
      let Q := indexDegree_series t (-(p z)) (p z * p z - b z)
      (f t z - Pᴴ * indexDegree_series t H (B - A) * P).PosSemidef ∧
      (indexDegree_series t H (B + A) - Qᴴ * f t z * Q).PosSemidef := by
    apply arcSlack_uniform
    intro z hz
    let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝[{w : ℂ | ‖w‖ = 1}] z
    have ht : Tendsto (@Prod.fst ℝ ℂ) l (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hs : ∀ᶠ x in l, 0 < x.1 :=
      tendsto_fst.eventually self_mem_nhdsWithin
    have hw : Tendsto (@Prod.snd ℝ ℂ) l (𝓝 z) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hp : Tendsto (fun x : ℝ × ℂ => p x.2) l (𝓝 (p z)) :=
      hw.smul tendsto_const_nhds
    have hb : Tendsto (fun x : ℝ × ℂ => b x.2) l (𝓝 (b z)) :=
      (hw.smul tendsto_const_nhds).add ((hw.pow 2).smul tendsto_const_nhds)
    have hW : Tendsto (fun x : ℝ × ℂ => W x.2) l (𝓝 (W z)) :=
      (tendsto_const_nhds.add hp).add hp.star
    have hF := hw.smul (tendsto_const_nhds (x := F))
    have hG := (hw.pow 2).smul (tendsto_const_nhds (x := G))
    have hV : Tendsto (fun x : ℝ × ℂ => V x.2) l (𝓝 (V z)) :=
      (((tendsto_const_nhds.add hF).add hF.star).add hG).add hG.star
    have hE : Tendsto (fun x : ℝ × ℂ => ((x.1:ℂ)^2)⁻¹ •
        (f x.1 x.2 - indexDegree_series x.1 (W x.2) (V x.2))) l (𝓝 0) := he z hz
    have hw' : ∀ᶠ x in l, ‖x.2‖ = 1 := tendsto_snd.eventually self_mem_nhdsWithin
    have hfac := hw'.mono fun _ hx => indexDegree_factor H C F G D hh hx
    exact arcSlack_expanded (α := ℝ × ℂ) (l := l)
      (t := Prod.fst) (p := fun x => p x.2) (b := fun x => b x.2)
      (W := fun x => W x.2) (V := fun x => V x.2) (f := fun x => f x.1 x.2)
      (H := H) (L := B) (p₀ := p z) (b₀ := b z) (W₀ := W z) (V₀ := V z)
      hδ hs ht hh hB hp hb hW hV (fun x => hf x.1 x.2) hE hfac
  filter_upwards [arcSlack_constant hh (hB.sub hA),arcSlack_constant hh (hB.add hA),hu]
    with t hL hU ht
  obtain ⟨P,Q,hP,hQ,h⟩ := indexDegree_trials H F G D t
  refine ⟨hL,hU,P,Q,hP,hQ,fun z hz => ?_⟩
  rw [(h z).1,(h z).2]
  exact ht z hz

end QuantumCommon
