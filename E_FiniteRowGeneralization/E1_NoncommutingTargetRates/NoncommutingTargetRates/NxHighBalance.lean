import NxHighUnits

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}

local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "I₀" => (Fin s → D) × ((Fin n → D) × Unit) × Unit

omit [DecidableEq D] in
theorem high_pair_cut (M : Matrix Y I₀ ℂ) (A : Sq Z) (B R : Sq Y)
    (h : R * M * (A ⊗ₖ ((B ⊗ₖ (1:Sq Unit)) ⊗ₖ (1:Sq Unit))) =
      M * (A ⊗ₖ ((B ⊗ₖ (1:Sq Unit)) ⊗ₖ (1:Sq Unit)))) :
    let N := M.submatrix id (high_pair Z Y)
    R * N * (A ⊗ₖ B) = N * (A ⊗ₖ B) := by
  have hh := congrArg (fun X : Matrix Y I₀ ℂ => X.submatrix id (high_pair Z Y)) h
  rw [Matrix.submatrix_mul _ _ _ (high_pair Z Y) _ (high_pair Z Y).bijective,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,
    Matrix.submatrix_mul M _ _ (high_pair Z Y) _ (high_pair Z Y).bijective,
    high_pair_apply] at hh
  exact hh

theorem high_balance [Nonempty D] [Fintype T] [DecidableEq T] [Nonempty T]
    (w : HighPair P V) (hu : μ ≤ 1)
    (hμ : μ • (1:Sq D) ≤ ExclusionMean (fun i => V i-P))
    (hl : (Fintype.card T:ℝ)*l ≤ μ*s/2)
    (h : HighChild V n l g)
    (x : D → ℂ) (hx : star x ⬝ᵥ x = 1) (hv : ∀ i, V i *ᵥ x = x)
    (H : Sq Z) (hd : ‖H-1‖ ≤ η) (ha : Hᴴ = H)
    (hc : AlphaSmall (Fintype.card D) (Fintype.card T) n s g 1 μ η) :
    ∃ F : CPMap (Z × Y) Y, F.krausSum = H ⊗ₖ (1:Sq Y) ∧
      (∀ k z, (F.kraus k).submatrix id (fun y => (z,y)) ∈ degreeSpace D n (3*g)) ∧
      ∀ k i, Tens n (V i) * F.kraus k * (RareProj (V i-P) s l ⊗ₖ RareProj (V i) n l) =
        F.kraus k * (RareProj (V i-P) s l ⊗ₖ RareProj (V i) n l) := by
  choose W hw hw' using high_child h
  let A := fun i => RareProj (V i-P) s l
  let B := fun i => RareProj (V i) n l ⊗ₖ (1:Sq Unit)
  have hz (i : T) : LinearMap.range (A i).mulVecLin ≤ exclusionDomain (V i-P) s l :=
    (ortho_spec (rareSpace (V i-P) s l)).2.2.le
  have hb := balance_from_exclusion (fun i => V i-P) w.test_star w.test_square hu hμ hl
    A hz V w.square B W hw hw' H hd ha (by simpa only [Fintype.card_unit] using hc)
  obtain ⟨M,hm,hm',hm''⟩ := hb.2 x hx hv
  obtain ⟨F,hf,hk⟩ := high_reindex M (high_pair Z Y)
  refine ⟨F,?_,?_,?_⟩
  · rw [hf,hm]
    simpa only [one_kronecker_one] using high_pair_apply H (1:Sq Y)
  · intro k z
    obtain ⟨j,hj⟩ := hk k
    rw [hj]
    exact hm' j (z,(),())
  intro k i
  obtain ⟨j,hj⟩ := hk k
  rw [hj]
  exact high_pair_cut _ _ _ _ (hm'' j i)

end NoncommutingTargetRates
