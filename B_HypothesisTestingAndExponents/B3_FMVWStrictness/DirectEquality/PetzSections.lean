import DirectContinuity
import QuantumSpectral.DirectFormula
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ}

theorem testing_minimum {f g : ℝ → Space m}
    (cf : Continuous f) (cg : Continuous g)
    (pf : ∀ s, (f s).PosDef) (pg : ∀ t, (g t).PosDef) (r : ℝ) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      (⨅ u ∈ Icc (0:ℝ) 1, ⨅ v ∈ Icc (0:ℝ) 1, hoeffding (f u) (g v) r) =
        hoeffding (f s) (g t) r := by
  have lower : LowerSemicontinuous fun p : ℝ × ℝ => hoeffding (f p.1) (g p.2) r := by
    intro p c hc
    obtain ⟨d,hc',hd⟩ := EReal.exists_between_coe_real hc
    simp only [hoeffding,lt_iSup_iff,exists_prop] at hd
    obtain ⟨a,ha,lt⟩ := hd
    have lift : Continuous (fun z : ℝ × ℝ => (f z.1,g z.2)) :=
      (cf.comp continuous_fst).prodMk (cg.comp continuous_snd)
    have hf : ∀ A ∈ range f, A.PosSemidef :=
      forall_mem_range.mpr fun s => (pf s).posSemidef
    have hg : ∀ B ∈ range g, B.PosSemidef :=
      forall_mem_range.mpr fun t => (pg t).posSemidef
    have co := (pair_moment_continuous hf hg d r ha).comp_continuous lift
      fun z => ⟨mem_range_self z.1,mem_range_self z.2⟩
    have h := (valueAt_iff _ _ _ _ ha.1).mp lt
    filter_upwards [(co.tendsto p).eventually_lt_const h] with z hz
    apply hc'.trans
    simp only [hoeffding,lt_iSup_iff,exists_prop]
    exact ⟨a,ha,(valueAt_iff _ _ _ _ ha.1).mpr hz⟩
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hk : K.Nonempty := ⟨(0,0),left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,best⟩ := (lower.lowerSemicontinuousOn K).exists_isMinOn hk
    (isCompact_Icc.prod isCompact_Icc)
  refine ⟨s,hs,t,ht,le_antisymm ?_ ?_⟩
  · exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le t (iInf_le _ ht)))
  · refine le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv => ?_
    have h := best (show (u,v) ∈ K from ⟨hu,hv⟩)
    exact h

end QuantumSpectral

#print axioms QuantumSpectral.testing_minimum
