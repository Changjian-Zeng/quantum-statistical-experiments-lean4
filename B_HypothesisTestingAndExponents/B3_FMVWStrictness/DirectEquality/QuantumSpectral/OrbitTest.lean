import QuantumSpectral.OrbitEstimate
import QuantumSpectral.OrbitMean
import QuantumSpectral.OrbitMeanRank
import QuantumSpectral.OrbitFlatSquare
import QuantumSpectral.UnitaryCommute
import QuantumSpectral.OrbitDual
import QuantumSpectral.OrderNet

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

theorem orbit_ceiling {d : ℕ} {G : Set (Space d)} {P : Mat (Fin d × Fin d)}
    (hc : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G))
    (v : Fin d × Fin d → ℂ) (b : ℝ) (h : ∀ g ∈ G, ‖star v ⬝ᵥ flat g‖^2 ≤ b) :
    (star v ⬝ᵥ P *ᵥ v).re ≤ b := by
  have cv : Convex ℝ {M : Mat (Fin d × Fin d) | (star v ⬝ᵥ M *ᵥ v).re ≤ b} := by
    intro M hm N hn a c ha he e
    change (star v ⬝ᵥ (a • M + c • N) *ᵥ v).re ≤ b
    rw [add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
      dotProduct_smul,Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hm ha)
      (mul_le_mul_of_nonneg_left hn he)).trans_eq (by rw [← add_mul,e,one_mul])
  refine convexHull_min ?_ cv hc
  rintro _ ⟨g,hg,rfl⟩
  change (star v ⬝ᵥ (vecMulVec (flat g) (star (flat g))) *ᵥ v).re ≤ b
  have key : (vecMulVec (flat g) (star (flat g))) *ᵥ v =
      (star (flat g) ⬝ᵥ v) • flat g := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [key,dotProduct_smul,smul_eq_mul,star_dotProduct (flat g),Complex.star_def,
    Complex.mul_re,Complex.conj_im,Complex.conj_re,neg_mul,sub_neg_eq_add,
    ← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
  exact h g hg

def gramSet (S : Set (Space m)) : Set (Space m) :=
  {Y | ∃ A ∈ S, Y*Yᴴ ≤ A}

theorem gram_root {A : Space m} (ha : A.PosSemidef) : ∃ Z : Space m, Z*Zᴴ = A := by
  obtain ⟨B,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  exact ⟨Bᴴ,by rw [conjTranspose_conjTranspose,e,Matrix.star_eq_conjTranspose]⟩

/-- A single positive test for the entire polynomial, chosen before the input
matrix, the bounding family and the ceiling. -/
theorem orbit_test {p : Space m → ℂ} (hp : Homogeneous n p) :
    ∃ f : Space m → ℝ, Trial m n f ∧
      (∀ X, ‖p X‖^2 ≤ (Nat.multichoose (m^2) n : ℝ) * f (X*Xᴴ)) ∧
      ∀ A : Space m, A.PosSemidef → ∀ b : ℝ, (∀ Y : Space m, Y*Yᴴ = A → ‖p Y‖^2 ≤ b) →
        f A ≤ b := by
  obtain ⟨V,hV⟩ := (homogeneous_iff p).mp hp
  have hu := unitaryPowers_unitary m n
  obtain ⟨P,hP,hc,comm⟩ := orbit_mean (unitaryPowers_compact m n)
    (unitaryPowers_nonempty m n) (unitaryPowers_mul m n) hu
  have hr := (orbit_rank (unitaryPowers_subset m n) hc).trans (word_degree _ _)
  obtain ⟨W,e⟩ := orbit_flat_square hP V
  let f := fun A : Space m => expectation (matTensorPow A n) (W * Wᴴ)
  have hf : Trial m n f := ⟨_,posSemidef_self_mul_conjTranspose W, fun _ _ => rfl⟩
  let v := fun Z : Space m => flat ((matTensorPow Z n)ᴴ * V)
  have ve (Z) : (star (v Z) ⬝ᵥ P *ᵥ v Z).re = f (Z*Zᴴ) := by
    unfold v
    rw [e _ (unitary_commute comm Z), Matrix.trace_mul_comm]
    simp only [f,expectation,word_mul,word_adj]
  refine ⟨f,hf,fun X => ?_,fun A ha b h => ?_⟩
  · have lo := orbit_estimate hP hc hu comm (v X)
    rw [ve] at lo
    have ev : star (v X) ⬝ᵥ flat (1 : Space (m^n)) = p X := by
      unfold v
      rw [flat_dot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_one,hV,evalWord]
    rw [ev] at lo
    exact lo.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
      (hf.nonneg (posSemidef_self_mul_conjTranspose X)))
  · obtain ⟨X,rfl⟩ := gram_root ha
    rw [← ve]
    apply orbit_ceiling hc
    rintro _ ⟨U,rfl⟩
    have eq : star (v X) ⬝ᵥ flat (matTensorPow U.val n) = p (X * U.val) := by
      unfold v
      rw [flat_dot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        hV,evalWord,word_mul]
    rw [eq]
    refine h _ ?_
    have un : U.val * U.valᴴ = 1 := U.property.2
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,un,Matrix.mul_one]

end QuantumSpectral
