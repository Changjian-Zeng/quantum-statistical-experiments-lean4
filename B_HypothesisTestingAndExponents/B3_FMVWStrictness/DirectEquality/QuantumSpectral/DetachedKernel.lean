import QuantumSpectral.MeetCurve
import QuantumSpectral.SplitTestOptimum

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

/-- Keeping the power inequality while dropping the support test is unsound,
even with a unit-trace alternative and a positive definite candidate. -/
theorem detached_kernel :
    ∃ G ∈ flatStates 2,
      (∀ h p : ℝ, (matPosRpow (tilt G 1 h) p).trace.re = 1) ∧
      (1 : Space 2) ∉ bareRegion (flatStates 2 ∪ {G}) := by
  obtain ⟨G,hg,ne,eq,_⟩ := split_endpoint_nonunique
  have a (p : ℝ) : matPosRpow G p = G := by simpa using (eq p).2.1
  have gg : G*G = G := by simpa only [a] using (eq 0).1
  refine ⟨G,hg,?_,?_⟩
  · intro h p
    rw [tilt,(eq _).2.1,a,gg,a,hg.2,Complex.one_re]
  rw [single_dom_iff hg.1 Matrix.PosSemidef.one]
  rintro (l|le|⟨h,_,w,_⟩)
  · norm_num [Matrix.trace,Fin.sum_univ_succ] at l
  · have m := meet_fixed (Y := 1) hg.1 (by simpa using le)
    exact ne (by simpa [supportProj,a] using m)
  · exact ne (by simpa [a] using w)

end QuantumSpectral
