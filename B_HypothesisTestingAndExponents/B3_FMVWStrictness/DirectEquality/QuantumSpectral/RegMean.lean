import QuantumSpectral.RegLimit
import QuantumSpectral.RegCongEnds

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

theorem weighted_zero (X Y : Space d) : weightedMean X Y 0 = X := by simp [weightedMean]
theorem weighted_one (X Y : Space d) : weightedMean X Y 1 = Y := by simp [weightedMean]

theorem weighted_seq (px : X.PosSemidef) (py : Y.PosSemidef) {e : ℕ → ℝ}
    (pe : ∀ i, 0 < e i) (ze : Tendsto e atTop (𝓝 0)) (hh : h ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => relativeArc (regAdd X (e i)) (regAdd Y (e i)) h)
      atTop (𝓝 (weightedMean X Y h)) := by
  rcases hh.1.eq_or_lt with z | u
  · subst h
    rw [weighted_zero]
    exact (reg_add_lim X ze).congr fun i => (reg_arc_zero (reg_add_pd px (pe i))
      (reg_add_pd py (pe i))).symm
  rcases hh.2.eq_or_lt with z | v
  · subst h
    rw [weighted_one]
    exact (reg_add_lim Y ze).congr fun i => (reg_arc_one (reg_add_pd px (pe i))
      (reg_add_pd py (pe i))).symm
  simp [weightedMean,u.ne',v.ne]
  exact reg_core_lim px py pe ze ⟨u,v⟩

theorem weighted_limit (px : X.PosSemidef) (py : Y.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e : ℝ => relativeArc (X + e • 1) (Y + e • 1) h)
      (𝓝[>] (0:ℝ)) (𝓝 (weightedMean X Y h)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro e he
  obtain ⟨l,s⟩ := tendsto_nhdsWithin_iff.mp he
  let u := fun i => if 0 < e i then e i else (1:ℝ)
  have t : e =ᶠ[atTop] u := s.mono fun i hi => (ite_eq_left (show 0 < e i from hi)).symm
  have p (i) : 0 < u i := by unfold u; split <;> linarith
  refine (weighted_seq px py p (l.congr' t) hh).congr' ?_
  filter_upwards [t] with i hi
  simp only [Function.comp_apply,regAdd,hi]

theorem weighted_arc (px : X.PosSemidef) (py : Y.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1) :
    arcLimit X Y (weightedMean X Y h) h := by
  have p (i : ℕ) : (0:ℝ) < 1/(i+1) := by positivity
  exact identity_noise px py p tendsto_one_div_add_atTop_nhds_zero_nat
    (weighted_seq px py p tendsto_one_div_add_atTop_nhds_zero_nat hh)

theorem weighted_pos (px : X.PosSemidef) (py : Y.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1) :
    (weightedMean X Y h).PosSemidef := by
  obtain ⟨u,v,p,q,_,_,k⟩ := weighted_arc px py hh
  exact (trial_limit (trial_trace d 1)
    (fun i => arc_positive _ (tilt_psd (p i).posSemidef (q i) 1) _) k).1

theorem weighted_bare (a : X ∈ bareRegion T) (b : Y ∈ bareRegion T) (hh : h ∈ Icc (0:ℝ) 1) :
    weightedMean X Y h ∈ bareRegion T :=
  bare_arc_limit a b hh (weighted_arc a.1 b.1 hh)

theorem weighted_swap (px : X.PosSemidef) (py : Y.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1) :
    weightedMean X Y h = weightedMean Y X (1-h) := by
  refine tendsto_nhds_unique (weighted_limit px py hh)
    ((weighted_limit py px (h := 1-h) ⟨by linarith [hh.2],by linarith [hh.1]⟩).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (reg_arc_swap (reg_add_pd px he) (reg_add_pd py he) h).symm

end QuantumSpectral

#print axioms QuantumSpectral.weighted_zero
#print axioms QuantumSpectral.weighted_one
#print axioms QuantumSpectral.weighted_seq
#print axioms QuantumSpectral.weighted_limit
#print axioms QuantumSpectral.weighted_arc
#print axioms QuantumSpectral.weighted_pos
#print axioms QuantumSpectral.weighted_bare
#print axioms QuantumSpectral.weighted_swap
