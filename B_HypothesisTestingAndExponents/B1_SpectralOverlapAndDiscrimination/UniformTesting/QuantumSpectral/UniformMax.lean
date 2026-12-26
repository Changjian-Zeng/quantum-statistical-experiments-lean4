import QuantumSpectral.UniformLimit
import QuantumSpectral.UniformMoment
import QuantumSpectral.UniformContinuous
import Mathlib.Topology.Semicontinuity.Basic

/-! The largest single-pair root is attained even in the presence of singular matrices. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S T : Set (Space m)}
  (ks : IsCompact S) (kt : IsCompact T) (ns : S.Nonempty) (nt : T.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (ht : ∀ Y ∈ T, Y.PosSemidef) (d r : ℝ)
  (v : ↥S → ↥T → ℝ)
  (hlim : ∀ x y, Tendsto (fun n : ℕ => (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ)))
    atTop (𝓝 (v x y)))

include ks kt ns nt hs ht hlim in
theorem pair_max_of_upper_psd
    (h : UpperSemicontinuous fun p : S × T => v p.1 p.2) :
    ∃ x y, (⨆ a, ⨆ b, v a b) = v x y := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp ks
  have : CompactSpace T := isCompact_iff_compactSpace.mp kt
  have := ns.to_subtype
  have := nt.to_subtype
  obtain ⟨⟨x,y⟩,_,highest⟩ := (h.upperSemicontinuousOn univ).exists_isMaxOn
    univ_nonempty isCompact_univ
  refine ⟨x,y,le_antisymm (ciSup_le fun a => ciSup_le fun b => ?_)
    (pair_root_le_sup_psd ks kt ns nt hs ht d r v hlim x y)⟩
  exact highest (show (a,b) ∈ univ from mem_univ _)

include hs ht hlim in
theorem pair_roots_upper_psd :
    UpperSemicontinuous fun p : S × T => v p.1 p.2 := by
  intro p u hu
  have cuts (x : S) (y : T) :=
    pair_limit_lt_iff (hs x.val x.property) (ht y.val y.property) d r (hlim x y) u
  obtain ⟨t,h,small⟩ := (cuts p.1 p.2).mp hu
  have lift : Continuous (fun z : S × T => (z.1.val,z.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have c := (pair_moment_continuous hs ht d r h).comp_continuous lift
    fun z => ⟨z.1.property,z.2.property⟩
  filter_upwards [(c.tendsto p).eventually_lt_const small] with z hz
  exact (cuts z.1 z.2).mpr ⟨t,h,hz⟩

include ks kt ns nt hs ht hlim in
theorem uniform_max_psd :
    ∃ x y, (⨆ a, ⨆ b, v a b) = v x y :=
  pair_max_of_upper_psd ks kt ns nt hs ht d r v hlim (pair_roots_upper_psd hs ht d r v hlim)

end QuantumSpectral

#print axioms QuantumSpectral.pair_max_of_upper_psd
#print axioms QuantumSpectral.pair_roots_upper_psd
#print axioms QuantumSpectral.uniform_max_psd
