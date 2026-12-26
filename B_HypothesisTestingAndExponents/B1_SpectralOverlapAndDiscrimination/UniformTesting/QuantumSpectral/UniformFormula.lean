import QuantumSpectral.UniformMoment

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy

theorem compact_hoeffding_upper (o : Bool) (r : ℝ) :
    compactRate X Y o r ≤ ⨅ i, ⨅ j, hoeffding (X i) (Y j) r := by
  refine le_iInf fun i => le_iInf fun j => cut_le fun d h => ?_
  rw [compact_lt kx ky] at h
  rw [← pair_formula (hx i) (hy j) o, pair_lt]
  obtain ⟨T,ht,u,hu,v,hv,l,k⟩ := h
  exact ⟨T,ht,u,hu,v,hv,l.mono fun _ hn => hn i,k.mono fun _ hn => hn j⟩

/-- The hardest pair may depend on both error weights. Only its equality of
root limits with the family is needed, separately at each cut. -/
theorem uniform_formula
    (roots : ∀ d r : ℝ, ∃ i j, ∃ v : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {X i} {Y j} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) atTop (𝓝 v))
    (o : Bool) (r : ℝ) :
    compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r := by
  refine le_antisymm (compact_hoeffding_upper kx ky hx hy o r) (cut_le fun d hd => ?_)
  obtain ⟨i,j,v,lim,hlim⟩ := roots d r
  have h : (d : EReal) < hoeffding (X i) (Y j) r :=
    (hd.trans_le (iInf_le _ i)).trans_le (iInf_le _ j)
  have vl : v < 1 := by
    rw [pair_limit_lt_iff (hx i) (hy j) d r lim]
    simp only [hoeffding,lt_iSup_iff,exists_prop] at h
    obtain ⟨t,ht,lt⟩ := h
    exact ⟨t,ht,(valueAt_iff _ _ _ _ ht.1).mp lt⟩
  have z := operational_roots_psd kx ky hx hy d r
  cases o
  · exact z.1.mpr (hlim.limsup_eq.trans_lt vl)
  · exact z.2.mpr (hlim.liminf_eq.trans_lt vl)

end QuantumSpectral

#print axioms QuantumSpectral.compact_hoeffding_upper
#print axioms QuantumSpectral.uniform_formula
