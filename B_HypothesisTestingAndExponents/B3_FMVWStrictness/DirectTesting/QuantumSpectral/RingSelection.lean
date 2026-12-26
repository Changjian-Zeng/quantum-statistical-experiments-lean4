import QuantumSpectral.VectorReadback
import QuantumSpectral.LinearPeakDisk
import QuantumSpectral.LinearPeakFinite

/-! A single full-rank qubit source. Every nonempty finite selection is
strict at every allowed threshold, but the entire compact circle attains. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

def inputRing : Set (Fin 1 → ℂ) := range fun z : Circle => fun _ => (z:ℂ)

theorem input_ring_properties :
    inputRing.Nonempty ∧ IsCompact inputRing ∧ (0 : Fin 1 → ℂ) ∉ inputRing ∧
    (∀ z ∈ inputRing, ∑ i, ‖z i‖^2 ≤ 1) ∧ (0 : Fin 1 → ℂ) ∈ vectorHull inputRing := by
  have f : Continuous (fun z : Circle => fun _ : Fin 1 => (z:ℂ)) :=
    continuous_pi fun _ => continuous_subtype_val
  refine ⟨range_nonempty _,isCompact_range f,?_,?_,?_⟩
  · rintro ⟨z,hz⟩
    have e : (z:ℂ) = 0 := congrFun hz 0
    have t : ‖(z:ℂ)‖ = 1 := Circle.norm_coe z
    rw [e,norm_zero] at t
    exact zero_ne_one t
  · rintro _ ⟨z,rfl⟩
    simp
  · rw [← vector_hull_iff]
    let F (z : ℂ) := columnEncode (fun _ : Fin 1 => z)
    have p : ∀ i j, ∃ q : Polynomial ℂ, ∀ z, F z i j = q.eval z := by
      intro i j
      by_cases hj : j = 0
      · subst j
        refine Fin.cases ?_ (fun k => ?_) i
        · exact ⟨0, fun z => by simp [F,columnEncode]⟩
        · exact ⟨Polynomial.X, fun z => by simp [F,columnEncode_succ]⟩
      · exact ⟨0, fun z => by simp [F,columnEncode,hj]⟩
    exact polynomial_disk p (fun z => mem_image_of_mem _ (mem_range_self z))

theorem ring_strict_selection (hr : Real.log 4 ≤ r) :
    let A := vectorSource (0 : Fin 1 → ℂ)
    let T := vectorStates inputRing
    strongRate {A} T r = r - Real.log 2 ∧
    (∀ U ⊆ inputRing, U.Nonempty → U.Finite →
      strongRate {A} (vectorStates U) r < r - Real.log 2) := by
  obtain ⟨ne,ck,zero,unit,center⟩ := input_ring_properties
  have hw : ∑ i, ‖(0 : Fin 1 → ℂ) i‖^2 ≤ 1 := by simp
  have hm : 0 < (1 : ℕ) := by decide
  refine ⟨(vector_readback hm ne ck unit hw hr).2.1.mpr center,?_⟩
  intro U su nu fu
  have h := vector_readback hm nu fu.isCompact (fun z hz => unit z (su hz)) hw hr
  apply lt_of_le_of_ne h.1
  intro he
  have k := vector_hull_iff.mpr (h.2.1.mp he)
  rw [finite_hull_eq (fu.image _)] at k
  obtain ⟨z,hz,k⟩ := k
  apply zero
  have e : z = 0 := by
    funext i
    simpa only [columnEncode_succ] using congrArg (fun X : Space 2 => X i.succ 0) k
  exact e ▸ su hz

end QuantumSpectral
