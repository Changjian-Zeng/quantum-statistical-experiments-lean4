import PairCount
import ClassBasis
import FixedRows
import RegularPair
import CenterMass

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2800000

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {T : Sq (Fin n → I)}

def wordBasis (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    PairClass I n → Sq (Fin n → I) := fiberBasis classOf

theorem word_ortho (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    BasisOrtho (wordBasis I n) := fiber_orth classOf (classOf_surjective I n)

theorem word_span :
    T ∈ Submodule.span ℂ (Set.range (wordBasis I n)) ↔ T ∈ arcOrbit I n := by
  rw [wordBasis, fiber_span]
  constructor
  · intro h σ x y
    exact (h x y _ _ (classOf_eq_iff.mpr ⟨σ,rfl,rfl⟩)).symm
  · intro h a b u v e
    obtain ⟨σ,rfl,rfl⟩ := classOf_eq_iff.mp e
    exact (h σ a b).symm

theorem word_mem (j : PairClass I n) : wordBasis I n j ∈ arcOrbit I n :=
  word_span.mp (Submodule.subset_span (Set.mem_range_self j))

theorem word_one (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    (1 : Sq (Fin n → I)) ∈ Submodule.span ℂ (Set.range (wordBasis I n)) :=
  word_span.mpr (arcOrbit I n).one_mem

theorem word_mul (h : T ∈ arcOrbit I n) (j : PairClass I n) :
    T * wordBasis I n j ∈ Submodule.span ℂ (Set.range (wordBasis I n)) :=
  word_span.mpr ((arcOrbit I n).mul_mem h (word_mem j))

theorem word_mass (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    center_mass (wordBasis I n) ∈ arcOrbit I n := by
  apply (arcOrbit I n).sum_mem
  exact fun j _ => (arcOrbit I n).mul_mem (word_mem j) ((arcOrbit I n).star_mem' (word_mem j))

theorem word_scale (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    center_scale (wordBasis I n) ∈ arcOrbit I n :=
  orbit_inv_sqrt (word_mass I n) (center_pos (word_one I n)).posSemidef

theorem word_comm (h : T ∈ arcOrbit I n) :
    T * center_mass (wordBasis I n) = center_mass (wordBasis I n) * T :=
  center_commute (word_ortho I n) (word_mul h) (word_mul ((arcOrbit I n).star_mem' h))

theorem word_scale_comm (h : T ∈ arcOrbit I n) :
    T * center_scale (wordBasis I n) = center_scale (wordBasis I n) * T :=
  center_scale_comm_of (word_one I n) (word_comm h)

theorem word_scaled (h : T ∈ arcOrbit I n) (j : PairClass I n) :
    let b := center_scale (wordBasis I n)
    b*T*b * wordBasis I n j ∈ Submodule.span ℂ (Set.range (wordBasis I n)) :=
  word_mul ((arcOrbit I n).mul_mem ((arcOrbit I n).mul_mem (word_scale I n) h)
    (word_scale I n)) j

def compressed (Z : Fin 2 → Sq I) (n : ℕ) : Fin 2 → Sq (PairClass I n) :=
  let b := center_scale (wordBasis I n)
  fun i => leftRep (wordBasis I n) (b * fcBlock Z n i * b)

theorem word_exact (Z : Fin 2 → Sq I) (n : ℕ) :
    Exact (fcBlock Z n) (compressed Z n) ∧ Exact (compressed Z n) (fcBlock Z n) ∧
      ((∀ i, IsQuantumState (Z i)) → ∀ i, IsQuantumState (compressed Z n i)) := by
  obtain ⟨s,t,u⟩ := regular_pair (Z := fcBlock Z n) (word_ortho I n)
    (center_scale_herm (wordBasis I n)) (center_scale_norm (word_one I n))
    (fun i => (word_scale_comm (arcOrbit_tensor (Z i) n)).symm)
    (fun i => word_scaled (arcOrbit_tensor (Z i) n))
  exact ⟨s,t,fun h => u (fcBlock_state h n)⟩

theorem word_intertwine (Z : Fin 2 → Sq I) (n : ℕ) (i : Fin 2) (l : Fin n → I) :
    let x := wordBasis I n
    fcBlock Z n i * basisK x l = center_mass x * basisK x l * compressed Z n i := by
  let x := wordBasis I n
  let b := center_scale x
  have h := basis_intertwine (word_ortho I n) (word_scaled (arcOrbit_tensor (Z i) n)) l
  have eq : (b * fcBlock Z n i * b) * center_mass x = fcBlock Z n i :=
    compress_recover (center_scale_norm (word_one I n))
      (word_scale_comm (arcOrbit_tensor (Z i) n)).symm
  have co := word_comm ((arcOrbit I n).mul_mem ((arcOrbit I n).mul_mem
    (word_scale I n) (arcOrbit_tensor (Z i) n)) (word_scale I n))
  change (b * fcBlock Z n i * b) * center_mass x = center_mass x * (b * fcBlock Z n i * b) at co
  change basisK x l * compressed Z n i = (b * fcBlock Z n i * b) * basisK x l at h
  dsimp only
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,← co,eq]

end WordFixed
#print axioms WordFixed.wordBasis
#print axioms WordFixed.word_ortho
#print axioms WordFixed.word_span
#print axioms WordFixed.word_mem
#print axioms WordFixed.word_one
#print axioms WordFixed.word_mul
#print axioms WordFixed.word_mass
#print axioms WordFixed.word_scale
#print axioms WordFixed.word_comm
#print axioms WordFixed.word_scale_comm
#print axioms WordFixed.word_scaled
#print axioms WordFixed.compressed
#print axioms WordFixed.word_exact
#print axioms WordFixed.word_intertwine
