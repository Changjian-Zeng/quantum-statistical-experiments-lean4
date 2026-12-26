import QuantumSpectral.SphereMoveMean
import QuantumSpectral.SphereSpan
import QuantumSpectral.SphereProject
import QuantumSpectral.SphereExt
import QuantumSpectral.OrbitTest

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

theorem sphere_kernel (hne : ∃ X : Space m, sq X = 1) (hn : 0 < n) :
    let W := wordSpan (univ : Set (Space m)) n
    ∃ P : Mat (Fin (m^n) × Fin (m^n)),
      P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) ''
        ((fun X : Space m => matTensorPow X n) '' {X | sq X = 1})) ∧
      (Module.finrank ℂ W : ℝ) * sq P = 1 ∧
      ∀ V ∈ W, (star (flat V) ⬝ᵥ P *ᵥ flat V).re = sq P * sq V := by
  let W := wordSpan (univ : Set (Space m)) n
  let G := (fun X : Space m => matTensorPow X n) '' {X | sq X = 1}
  obtain ⟨P,hP,diag⟩ := sphere_mean n hne
  have hp : P.PosSemidef := by
    have cv : Convex ℝ {A : Mat (Fin (m^n) × Fin (m^n)) | A.PosSemidef} :=
      fun _ hx _ hy _ _ ha hb _ => (PosSemidef.smul hx ha).add (PosSemidef.smul hy hb)
    exact convexHull_min (by rintro _ ⟨g, _, rfl⟩; exact posSemidef_vecMulVec_self_star (flat g))
      cv hP
  have sub : G ⊆ (W : Set (Space (m^n))) := by
    rintro _ ⟨X,_,rfl⟩
    exact Submodule.subset_span ⟨⟨X,mem_univ X⟩,rfl⟩
  have hg : ∀ g ∈ G, sq g = 1 := by
    rintro _ ⟨X,hX,rfl⟩
    have eq : (Xᴴ * X).trace = 1 := Complex.ext hX
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm
    rw [sq,sphere_word,eq,one_pow,Complex.one_re]
  have hs := sphere_form hp diag hn
  refine ⟨P,hP,tight_trace sub hg hP hs,fun V hv => ?_⟩
  rw [hs V V hv hv,flat_dot,Complex.re_ofReal_mul]
  rfl

theorem sphere_bound (hne : ∃ X : Space m, sq X = 1) (hn : 0 < n)
    (V : Space (m^n)) (hV : V ∈ symSubalg m n) {b : ℝ}
    (h : ∀ Z : Space m, sq Z ≤ 1 → ‖evalWord n V Z‖ ≤ b) :
    sq V ≤ (Nat.multichoose (m^2) n : ℝ) * b^2 := by
  obtain ⟨P,hP,tr,ev⟩ := sphere_kernel hne hn
  have e := ev V (sphere_span hV)
  have hv : sq P * sq V ≤ b^2 := by
    rw [← e]
    apply orbit_ceiling hP
    rintro _ ⟨Z,hz,rfl⟩
    rw [flat_dot]
    exact pow_le_pow_left₀ (norm_nonneg _) (h Z (le_of_eq hz)) _
  let k := Module.finrank ℂ (wordSpan (univ : Set (Space m)) n)
  have l : (k:ℝ) ≤ (Nat.multichoose (m^2) n : ℝ) := Nat.cast_le.mpr (word_degree _ _)
  exact calc
    sq V = (k:ℝ) * (sq P * sq V) := by rw [← mul_assoc,show (k:ℝ)*sq P = 1 from tr,one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right l (sq_nonneg _))

end QuantumSpectral
