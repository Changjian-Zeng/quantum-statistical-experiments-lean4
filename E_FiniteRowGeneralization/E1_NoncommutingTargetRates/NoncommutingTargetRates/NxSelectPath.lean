import NxSelectPhysical

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

variable {O : Type} [Fintype O] [DecidableEq O] 

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))



theorem SelectPath.run {h : Bx} {L : Ms → CPMap W O} {T : ∀ J : Js, Is J → CPMap W O}
    {M : Matrix O W ℂ} (hx : SelectPath h P L T M) (hp : P * P = P) (ha : Pᴴ = P)
    (R : Matrix O W ℂ → Prop) (hc : ∀ c : ℝ, ∀ X, R X → R (c • X))
    (hl : ∀ (S : Ms) (j : Fin (L S).krausLen) (N : Sq W), SelectLegal P S.val (K+(K+h.d)) N → R ((L S).kraus j * N))
    (ht : ∀ (J : Js) (i : Is J) (u : Fin (T J i).krausLen) (N : Sq W), SelectLegal P J.val (K+(K+h.d)) N → R ((T J i).kraus u * N)) :
    R M := by
  rcases hx with ⟨S,i,j,rfl⟩ | ⟨J,i,j,u,rfl⟩
  · exact hl S j _ ((select_main h hp ha S.val S.property).2.1 i)
  exact hc _ _ (ht J i u _ ((select_test h hp ha J i).2 j))

omit [DecidableEq D] [DecidableEq O] in
theorem select_safe_col (H : Sq O) (R Q N : Sq W) (X : Matrix O W ℂ)
    (h : H * X * Q * R = X * Q * R)
    (hq : Q * N = N) (hr : R * N * R = N * R) :
    H * (X * N) * R = X * N * R := by
  have he (A : Matrix O W ℂ) : A * Q * R * N * R = A * N * R := by
    rw [Matrix.mul_assoc _ N,Matrix.mul_assoc,← Matrix.mul_assoc R,hr,
      ← Matrix.mul_assoc,Matrix.mul_assoc A,hq]
  have hh := congrArg (fun Z : Matrix O W ℂ => Z * N * R) h
  rw [he,he,Matrix.mul_assoc H X N] at hh
  exact hh

theorem SelectPath.safe {h : Bx} {L : Ms → CPMap W O} {T : ∀ J : Js, Is J → CPMap W O}
    {M : Matrix O W ℂ} (hx : SelectPath h P L T M) (hp : P * P = P) (ha : Pᴴ = P)
    (H : Sq O) (hv : Commute P V) (l : ℕ)
    (hl : ∀ S j, H * (L S).kraus j * OccupQ P S.val * RareProj V m l =
      (L S).kraus j * OccupQ P S.val * RareProj V m l)
    (ht : ∀ J i u, H * (T J i).kraus u * OccupQ P J.val * RareProj V m l =
      (T J i).kraus u * OccupQ P J.val * RareProj V m l) :
    H * M * RareProj V m l = M * RareProj V m l := by
  refine hx.run hp ha (fun X => H * X * RareProj V m l = X * RareProj V m l)
    (fun c X hX => ?_) (fun S j N hn => ?_) (fun J i u N hn => ?_)
  · rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,hX]
  · exact select_safe_col H _ _ N _ (hl S j) hn.fixed (hn.safe V hv l)
  exact select_safe_col H _ _ N _ (ht J i u) hn.fixed (hn.safe V hv l)

theorem SelectPath.low {h : Bx} {L : Ms → CPMap W O} {T : ∀ J : Js, Is J → CPMap W O}
    {M : Matrix O W ℂ} (hx : SelectPath h P L T M) (hp : P * P = P) (ha : Pᴴ = P)
    (hl : l < K/3) :
    M * RareProj P m l = 0 ∨ ∃ S : Ms, S.val.card ≤ l ∧
      ∃ j, M * RareProj P m l = (L S).kraus j * Occup P S.val := by
  rcases hx with ⟨S,i,j,rfl⟩ | ⟨J,i,j,u,rfl⟩
  · rw [Matrix.mul_assoc,select_low_rare h hp ha hl]
    split
    · next hh => exact Or.inr ⟨S,hh.1,j,rfl⟩
    exact Or.inl (Matrix.mul_zero _)
  left
  rw [Matrix.smul_mul,Matrix.mul_assoc,select_test_rare h hp ha (by omega),
    Matrix.mul_zero,smul_zero]

end NoncommutingTargetRates
