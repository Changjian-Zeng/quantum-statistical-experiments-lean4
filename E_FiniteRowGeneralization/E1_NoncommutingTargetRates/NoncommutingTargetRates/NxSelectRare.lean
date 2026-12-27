import NxSelectBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

open SymmetricCondition

theorem select_off (hp : P * P = P) {A S : Sx} (h : ¬ A ⊆ S) :
    Occup P A * RestMode P S = 0 := by
  obtain ⟨j,hj,hs⟩ := not_subset.mp h
  dsimp only
  rw [occup_tensor_mul]
  ext x y
  rw [Matrix.zero_apply]
  apply prod_eq_zero (mem_univ j)
  dsimp only
  rw [ite_eq_left hj,ite_eq_right hs,Matrix.sub_mul,Matrix.one_mul,hp,sub_self,Matrix.zero_apply]

theorem select_rare_ker (M : Sq W)
    (he : ∀ S : Sx, S.card ≤ l → M * RestMode P S = 0) :
    rareSpace P m l ≤ LinearMap.ker M.mulVecLin := by
  unfold rareSpace
  refine iSup_le fun S => iSup_le fun hs => ?_
  rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul]
  exact (congrArg Matrix.mulVecLin (he S hs)).trans Matrix.mulVecLin_zero

theorem select_rare_zero (M : Sq W) (h : rareSpace P m l ≤ LinearMap.ker M.mulVecLin) :
    M * RareProj P m l = 0 := by
  have hh := ((ortho_spec (rareSpace P m l)).2.2.le.trans h)
  rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul] at hh
  apply Matrix.mulVec_injective
  exact funext fun x => LinearMap.congr_fun (hh.trans Matrix.mulVecLin_zero.symm) x

theorem select_rare_off (hp : P * P = P) {A : Sx} (h : l < A.card) :
    Occup P A * RareProj P m l = 0 := by
  apply select_rare_zero
  apply select_rare_ker
  intro S hs
  exact select_off (A := A) (S := S) hp (fun hi => h.not_ge ((card_le_card hi).trans hs))

theorem select_rare_mode (hp : P * P = P) (ha : Pᴴ = P) (A : Sx) :
    RareProj P m l * Occup P A = if A.card ≤ l then Occup P A else 0 := by
  split
  · next h =>
      apply rare_fix P _ l A h
      intro j hj
      rw [ite_eq_right hj,hp]
  next h =>
    have he := congrArg Matrix.conjTranspose (select_rare_off hp (lt_of_not_ge h))
    rwa [conjTranspose_mul,occup_star ha,(ortho_spec _).1,conjTranspose_zero] at he

theorem select_rare_sum (hp : P * P = P) (ha : Pᴴ = P) (m l : ℕ) :
    RareProj P m l = ∑ A : Finset (Fin m) with A.card ≤ l, Occup P A := by
  conv_lhs => rw [← Matrix.mul_one (RareProj P m l),← occup_total (D := Fin m) P]
  rw [Matrix.mul_sum,sum_filter]
  exact sum_congr rfl fun A _ => select_rare_mode hp ha A

theorem select_rare_fix {M : Sq W} (h : M ∈ OccupSpan (Fin m) P d) (hv : Commute P V)
    (l : ℕ) : RareProj V m l * M * RareProj V m l = M * RareProj V m l := by
  rw [Matrix.mul_assoc]
  apply fix_mul _ (ortho_spec _).2.1
  rw [(ortho_spec _).2.2]
  rintro _ ⟨x,rfl⟩
  rw [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec]
  exact select_rare h hv _ _ (by rw [← (ortho_spec (rareSpace V m l)).2.2]; exact ⟨x,rfl⟩)

end NoncommutingTargetRates
