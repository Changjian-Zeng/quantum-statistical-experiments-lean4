import QuantumSpectral.RegOrder

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

theorem weighted_mono {U V : Space d} (px : X.PosSemidef) (py : Y.PosSemidef)
    (pu : U.PosSemidef) (pv : V.PosSemidef) (a : X ≤ U) (b : Y ≤ V)
    (hh : h ∈ Icc (0:ℝ) 1) :
    weightedMean X Y h ≤ weightedMean U V h :=
  (weighted_iff pu pv (weighted_pos px py hh) hh).mpr fun _ _ hf =>
    (reg_ag_limit hh (weighted_arc px py hh) hf).trans
      (reg_read_mono hf px py pu pv a b hh)

theorem weighted_greatest (px : X.PosSemidef) (py : Y.PosSemidef)
    (hh : h ∈ Icc (0:ℝ) 1) :
    IsGreatest {Z : Space d | arcLimit X Y Z h} (weightedMean X Y h) := by
  refine ⟨weighted_arc px py hh, ?_⟩
  intro Z lim
  have pz : Z.PosSemidef := by
    obtain ⟨u,v,p,q,_,_,k⟩ := lim
    exact (trial_limit (trial_trace d 1)
      (fun i => arc_positive _ (tilt_psd (p i).posSemidef (q i) 1) _) k).1
  exact (weighted_iff px py pz hh).mpr (fun _ _ hf => reg_ag_limit hh lim hf)

theorem weighted_pd (px : X.PosDef) (py : Y.PosDef) (hh : h ∈ Icc (0:ℝ) 1) :
    weightedMean X Y h = relativeArc X Y h := by
  apply le_antisymm
  · exact reg_dom_pd px py (weighted_pos px.posSemidef py.posSemidef hh) hh
      (fun _ _ hf => reg_ag_limit hh (weighted_arc px.posSemidef py.posSemidef hh) hf)
  exact (weighted_greatest px.posSemidef py.posSemidef hh).2
    ⟨fun _ => X,fun _ => Y,fun _ => px,fun _ => py.posSemidef,
      tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩

theorem weighted_above {u v : ℕ → Space d} (px : X.PosSemidef) (py : Y.PosSemidef)
    (pu : ∀ i, (u i).PosDef) (pv : ∀ i, (v i).PosDef)
    (lu : Tendsto u atTop (𝓝 X)) (lv : Tendsto v atTop (𝓝 Y))
    (au : ∀ i, X ≤ u i) (av : ∀ i, Y ≤ v i) (hh : h ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => relativeArc (u i) (v i) h) atTop (𝓝 (weightedMean X Y h)) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  by_contra fail
  choose φ m bad using frequently_atTop.mp (not_eventually.mp fail)
  have lm : Tendsto φ atTop atTop := tendsto_atTop_mono m tendsto_id
  obtain ⟨Z,ψ,_,k,l⟩ := arc_cluster (fun i => pu (φ i))
    (fun i => (pv (φ i)).posSemidef) (lu.comp lm) (lv.comp lm) hh
  have le : weightedMean X Y h ≤ Z := by
    apply ge_of_tendsto k
    filter_upwards with i
    rw [← weighted_pd (pu _) (pv _) hh]
    exact weighted_mono px py (pu _).posSemidef (pv _).posSemidef (au _) (av _) hh
  rw [le_antisymm ((weighted_greatest px py hh).2 l) le] at k
  obtain ⟨i,w⟩ := (k.eventually_mem hs).exists
  exact bad (ψ i) w

end QuantumSpectral

#print axioms QuantumSpectral.weighted_mono
#print axioms QuantumSpectral.weighted_greatest
#print axioms QuantumSpectral.weighted_pd
#print axioms QuantumSpectral.weighted_above
