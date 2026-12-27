import ChebyshevSelector
import NonorthogonalBalancing
import SupportCompletion
import NxDegreeBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r


omit [Fintype D] in
theorem select_slots (P : Sq D) (S : Sx) : SlotsOn S (OccupQ P S) := by
  refine ⟨OccupTensor (fun _ : ↥S => 1 - P),fun y x => ?_⟩
  dsimp only [Matrix.of_apply,Function.comp_apply]
  rw [← prod_mul_prod_compl S]
  congr 1
  · rw [← S.prod_attach]
    exact prod_congr rfl fun i _ => by rw [ite_eq_left i.property]
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi),Matrix.one_apply]

omit [Fintype D] in
theorem select_occup_degree (P : Sq D) (m d : ℕ) :
    OccupSpan (Fin m) P d ≤ degreeSpace D m d := by
  rw [degree_space]
  apply Submodule.span_le.mpr
  rintro M ⟨S,hs,rfl⟩
  exact (select_slots P S).dim_low hs

theorem select_rest {M : Sq W} (h : M ∈ OccupSpan (Fin m) P d) (hv : Commute P V)
    (S : Sx) :
    LinearMap.range (RestMode V S).mulVecLin ≤
      (LinearMap.range (RestMode V S).mulVecLin).comap M.mulVecLin := by
  have he : Commute M (RestMode V S) := by
    apply occup_commute h
    intro j
    split
    · exact Commute.one_right _
    · exact hv
  rintro _ ⟨y,rfl⟩
  refine ⟨M *ᵥ y,?_⟩
  change RestMode V S *ᵥ (M *ᵥ y) = M *ᵥ (RestMode V S *ᵥ y)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he.eq]

theorem select_rare {M : Sq W} (h : M ∈ OccupSpan (Fin m) P d) (hv : Commute P V)
    (l : ℕ) (x : W → ℂ) (hx : x ∈ rareSpace V m l) :
    M *ᵥ x ∈ rareSpace V m l := by
  have hh : rareSpace V m l ≤ (rareSpace V m l).comap M.mulVecLin := by
    unfold rareSpace
    refine iSup_le fun S => iSup_le fun hs => (select_rest h hv S).trans ?_
    exact Submodule.comap_mono (le_iSup_of_le S (le_iSup_of_le hs le_rfl))
  exact hh hx

omit [DecidableEq D] in
theorem select_commute (hpa : Pᴴ = P) (hva : Vᴴ = V) (hv : V * P = P) :
    Commute P V := by
  have he := congrArg Matrix.conjTranspose hv
  rw [conjTranspose_mul,hpa,hva] at he
  exact he.trans hv.symm

end NoncommutingTargetRates
