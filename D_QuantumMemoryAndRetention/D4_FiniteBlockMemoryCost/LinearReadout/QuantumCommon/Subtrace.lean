import QuantumCommon.RootOrder
import QuantumCommon.CommonSupport

namespace QuantumCommon
open Matrix QCert Filter
open scoped ComplexOrder
variable {I : Type} [Fintype I] {A B : Sq I}

theorem subtrace_le : A.trace.re ∈ upperBounds (commonTraces A B) := by
  rintro _ ⟨Z,_,h,_,rfl⟩
  have hu := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at hu

theorem common_has_zero (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (0:ℝ) ∈ commonTraces A B :=
  ⟨0, PosSemidef.zero, by rwa [sub_zero], by rwa [sub_zero], by simp⟩

theorem psd_mass_nn (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ) :
    0 ≤ maximalMass A B n :=
  le_csSup ⟨_, subtrace_le⟩ (common_has_zero (tpow_psd ha n) (tpow_psd hb n))

theorem self_mass (ha : A.PosSemidef) (ht : A.trace = 1) (n : ℕ) :
    maximalMass A A n = 1 := by
  have h : (tpow A n).trace.re ∈ commonTraces (tpow A n) (tpow A n) :=
    ⟨tpow A n, tpow_psd ha n, by rw [sub_self]; exact PosSemidef.zero,
      by rw [sub_self]; exact PosSemidef.zero,rfl⟩
  have e := le_antisymm (csSup_le ⟨_,h⟩ subtrace_le) (le_csSup ⟨_,subtrace_le⟩ h)
  rw [tpow_trace,ht,one_pow,Complex.one_re] at e
  exact e


theorem self_root (ha : A.PosSemidef) (ht : A.trace = 1) :
    commonRoot A A = 1 := by
  have he : (fun n : ℕ => (maximalMass A A n)^(1/(n:ℝ))) = fun _ => (1:ℝ) := by
    funext n
    rw [self_mass ha ht, Real.one_rpow]
  unfold commonRoot
  rw [he]
  exact (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).limUnder_eq

end QuantumCommon
