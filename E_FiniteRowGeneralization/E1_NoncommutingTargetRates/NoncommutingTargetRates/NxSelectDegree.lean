import NxSelectPath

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


omit [Fintype D] in
theorem select_degree_mono {p q : ℕ} (h : p ≤ q) :
    degreeSpace D m p ≤ degreeSpace D m q := by
  apply Submodule.span_mono
  rintro X ⟨S,hs,A,ha⟩
  exact ⟨S,hs.trans h,A,ha⟩

omit [DecidableEq O] [Fintype O] in
theorem select_degree_slice [Nonempty D] {A : Matrix O W ℂ} {B : Sq W}
    (f : W → O) (ha : A.submatrix f id ∈ degreeSpace D m g)
    (hb : B ∈ degreeSpace D m d) :
    (A * B).submatrix f id ∈ degreeSpace D m (g+d) := by
  have hh : (A * B).submatrix f id = A.submatrix f id * B := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hh]
  exact degree_mul ha hb

theorem SelectPath.degree [Nonempty D] {h : Bx} {L : Ms → CPMap W O}
    {T : ∀ J : Js, Is J → CPMap W O} {M : Matrix O W ℂ}
    (hx : SelectPath h P L T M) (hp : P * P = P) (ha : Pᴴ = P) (f : W → O)
    (hl : ∀ S j, ((L S).kraus j).submatrix f id ∈ degreeSpace D m d)
    (ht : ∀ J i u, ((T J i).kraus u).submatrix f id ∈ degreeSpace D m d) :
    M.submatrix f id ∈ degreeSpace D m (d+(K+(K+h.d))) := by
  refine hx.run hp ha (fun X => X.submatrix f id ∈ degreeSpace D m (d+(K+(K+h.d))))
    (fun c X hX => ?_) (fun S j N hn => ?_) (fun J i u N hn => ?_)
  · rw [← Complex.coe_smul]
    exact Submodule.smul_mem _ _ hX
  · exact select_degree_slice f (hl S j) hn.degree
  exact select_degree_slice f (ht J i u) hn.degree

theorem SelectPath.degree_plain [Nonempty D] {h : Bx} {L : Ms → CPMap W W}
    {T : ∀ J : Js, Is J → CPMap W W} {M : Sq W} {q : ℕ}
    (hx : SelectPath h P L T M) (hp : P * P = P) (ha : Pᴴ = P)
    (hl : ∀ S j, (L S).kraus j ∈ degreeSpace D m (K+g+3*q))
    (ht : ∀ J i u, (T J i).kraus u ∈ degreeSpace D m (K+3*q)) :
    M ∈ degreeSpace D m (K+2*(K+h.d)+2+g+3*q) := by
  have ht' := fun J i u => select_degree_mono
    (show K+3*q ≤ K+g+3*q by omega) (ht J i u)
  exact select_degree_mono (by omega : K+g+3*q+(K+(K+h.d)) ≤ K+2*(K+h.d)+2+g+3*q)
    (hx.degree hp ha id hl ht')

end NoncommutingTargetRates
