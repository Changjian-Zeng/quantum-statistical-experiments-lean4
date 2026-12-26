import ArcResult

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

omit [DecidableEq O] in
theorem split_reverse {x : O → Sq I} {m : J → ℝ} {S : J → Sq I}
    (s : AtSpectrum (center_mass x) m S) (hs : ∑ j, S j = 1) :
    ∑ p, (m p.1)⁻¹ • (splitCol S (basisK x) p * (splitCol S (basisK x) p)ᴴ) = (1 : Sq I) := by
  rw [Fintype.sum_prod_type, ← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [splitCol, conjTranspose_mul, (s.herm j).eq]
  rw [← Finset.smul_sum]
  have t : (∑ l, S j * basisK x l * ((basisK x l)ᴴ * S j)) =
      S j * center_mass x * S j := by
    rw [center_mass, ← basis_sum x, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
  rw [t,s.eigR,Matrix.smul_mul,s.idem,Complex.coe_smul,inv_smul_smul₀ (s.pos j).ne']

theorem word_frame (Z : Fin 2 → Sq I) (n : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (m : D → ℝ) (R : D → Matrix (Fin n → I) (PairClass I n) ℂ),
      (∀ j, 0 < m j) ∧ (∑ j, (R j)ᴴ * R j = 1) ∧
      (∑ j, (m j)⁻¹ • (R j * (R j)ᴴ) = 1) ∧
      ∀ j i, fcBlock Z n i * R j = (m j:ℂ) • (R j * compressed Z n i) := by
  have hp := center_pos (word_one I n)
  obtain ⟨J,fj,m,S,s⟩ := atAngle_spectrum hp.posSemidef
  have a := mass_complete hp s
  exact ⟨J × (Fin n → I),inferInstance,fun p => m p.1,splitCol S (basisK (wordBasis I n)),
    fun p => s.pos p.1,splitCol_norm s a (basis_gram (word_ortho I n)),split_reverse s a,
    fun p i => splitCol_intertwine s (mass_commute hp s (word_comm (arcOrbit_tensor (Z i) n)))
      (word_intertwine Z n i) p⟩

end ArcOrder
#print axioms ArcOrder.split_reverse
#print axioms ArcOrder.word_frame
