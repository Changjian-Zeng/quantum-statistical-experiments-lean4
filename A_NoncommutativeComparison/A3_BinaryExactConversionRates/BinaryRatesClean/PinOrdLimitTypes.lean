import PinOrdLimitGroup
import TypeCount

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open CongruentForms BlockDiagMemory
open scoped Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def wordRep (n : ℕ) (U : Rot D) : Sq (Fin n → D) := tensorPowerMat U.val n

def pairRep (n : ℕ) (U : Rot D) : Sq ((Fin n → D) × (Fin n → D)) :=
  wordRep n U ⊗ₖ (wordRep n U).map (starRingEnd ℂ)

theorem word_one (n : ℕ) : wordRep n (1 : Rot D) = 1 :=
  tensorPowerMat_one n

theorem word_mul (n : ℕ) (U V : Rot D) :
    wordRep n (U * V) = wordRep n U * wordRep n V :=
  (tensorPowerMat_mul U.val V.val n).symm

theorem word_inv (n : ℕ) (U : Rot D) : wordRep n U⁻¹ = (wordRep n U)ᴴ :=
  (tensorPowerMat_conjTranspose U.val n).symm

theorem word_iso (n : ℕ) (U : Rot D) : (wordRep n U)ᴴ * wordRep n U = 1 := by
  rw [← word_inv,← word_mul,inv_mul_cancel,word_one]

theorem word_coiso (n : ℕ) (U : Rot D) : wordRep n U * (wordRep n U)ᴴ = 1 := by
  rw [← word_inv,← word_mul,mul_inv_cancel,word_one]

theorem pair_one (n : ℕ) : pairRep n (1 : Rot D) = 1 := by
  rw [pairRep,word_one,Matrix.map_one _ (map_zero _) (map_one _),one_kronecker_one]

theorem pair_mul (n : ℕ) (U V : Rot D) :
    pairRep n (U * V) = pairRep n U * pairRep n V := by
  unfold pairRep
  rw [word_mul,Matrix.map_mul,mul_kronecker_mul]

theorem pair_inv (n : ℕ) (U : Rot D) : pairRep n U⁻¹ = (pairRep n U)ᴴ := by
  unfold pairRep
  rw [word_inv,conjTranspose_kronecker,Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]

theorem pair_iso (n : ℕ) (U : Rot D) : (pairRep n U)ᴴ * pairRep n U = 1 := by
  rw [← pair_inv,← pair_mul,inv_mul_cancel,pair_one]

theorem pair_coiso (n : ℕ) (U : Rot D) : pairRep n U * (pairRep n U)ᴴ = 1 := by
  rw [← pair_inv,← pair_mul,mul_inv_cancel,pair_one]

theorem orbit_bound {S J K : Type} [Fintype J] [Fintype K]
    (R : S → Sq J) (index : J → J → K) (t : S → K → ℂ)
    (h : ∀ U i j, R U i j = t U (index i j)) (x : J → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun U => R U *ᵥ x)) ≤ Fintype.card K := by
  let L : (K → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun f => (Matrix.of fun i j => f (index i j)) *ᵥ x
      map_add' := fun f g =>
        Matrix.add_mulVec (Matrix.of fun i j => f (index i j)) (Matrix.of fun i j => g (index i j)) x
      map_smul' := fun c f => Matrix.smul_mulVec c (Matrix.of fun i j => f (index i j)) x }
  refine (Submodule.finrank_mono (t := L.range) ?_).trans
    ((LinearMap.finrank_range_le L).trans_eq (Module.finrank_pi ℂ))
  apply Submodule.span_le.mpr
  rintro _ ⟨U,rfl⟩
  refine ⟨t U,congrArg (fun M : Sq J => M *ᵥ x) ?_⟩
  ext i j : 1
  exact (h U i j).symm

abbrev Correlation (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) := ↥(typeSet (D × D) n)

def correlation (a b : Fin n → D) : Correlation D n :=
  ⟨wordType (fun i => (a i,b i)),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def amplitude (U : Rot D) (t : Correlation D n) : ℂ :=
  ∏ j : D × D, U.val j.1 j.2 ^ t.val j

theorem word_entry (U : Rot D) (a b : Fin n → D) :
    wordRep n U a b = amplitude U (correlation a b) := by
  rw [wordRep,tensorPowerMat_apply]
  exact word_prod (fun j : D × D => U.val j.1 j.2) (fun i => (a i,b i))

theorem word_dim (x : (Fin n → D) → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun U : Rot D => wordRep n U *ᵥ x)) ≤
      (n+1)^(Fintype.card D ^ 2) := by
  refine (orbit_bound (wordRep n) correlation amplitude word_entry x).trans ?_
  simpa only [Correlation,Fintype.card_coe,Fintype.card_prod,pow_two] using type_card (D × D) n

theorem pair_dim (x : ((Fin n → D) × (Fin n → D)) → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun U : Rot D => pairRep n U *ᵥ x)) ≤
      (n+1)^(2 * Fintype.card D ^ 2) := by
  refine (orbit_bound (pairRep n) (fun i j => (correlation i.1 j.1,correlation i.2 j.2))
    (fun U t => amplitude U t.1 * conj (amplitude U t.2)) ?_ x).trans ?_
  · intro U i j
    simp only [pairRep,kroneckerMap_apply,Matrix.map_apply,word_entry]
  · rw [Fintype.card_prod,two_mul,pow_add]
    have h : Fintype.card (Correlation D n) ≤ (n+1)^(Fintype.card D ^ 2) := by
      simpa only [Correlation,Fintype.card_coe,Fintype.card_prod,pow_two] using type_card (D × D) n
    exact Nat.mul_le_mul h h

end PinOrd
#print axioms PinOrd.wordRep
#print axioms PinOrd.pairRep
#print axioms PinOrd.word_one
#print axioms PinOrd.word_mul
#print axioms PinOrd.word_inv
#print axioms PinOrd.word_iso
#print axioms PinOrd.word_coiso
#print axioms PinOrd.pair_one
#print axioms PinOrd.pair_mul
#print axioms PinOrd.pair_inv
#print axioms PinOrd.pair_iso
#print axioms PinOrd.pair_coiso
#print axioms PinOrd.orbit_bound
#print axioms PinOrd.Correlation
#print axioms PinOrd.correlation
#print axioms PinOrd.amplitude
#print axioms PinOrd.word_entry
#print axioms PinOrd.word_dim
#print axioms PinOrd.pair_dim
