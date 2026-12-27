import NxHighRare
import NxHighFill

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

theorem high_merge (K : Matrix Y (Z × Y) ℂ) (A : Sq Z) (B : Sq Y)
    (X : Sq Z) (M : Sq Y) (z : Z → ℂ) (hx : X *ᵥ z = z)
    (hk : M * K * (A ⊗ₖ B) = K * (A ⊗ₖ B)) :
    (X ⊗ₖ M) * (HighFill Y z * K) * (A ⊗ₖ B) =
      (HighFill Y z * K) * (A ⊗ₖ B) := by
  rw [← Matrix.mul_assoc,high_fill_fix hx,Matrix.mul_assoc (HighFill Y z) M,
    Matrix.mul_assoc (HighFill Y z),hk,Matrix.mul_assoc]

theorem HighSplit.merge (u : HighSplit S s n) (w : HighPair P V)
    (K : Matrix Y (Z × Y) ℂ) (x : D → ℂ) (i : T) (hx : V i *ᵥ x = x)
    (hk : Tens n (V i) * K * (RareProj (V i-P) s l ⊗ₖ RareProj (V i) n l) =
      K * (RareProj (V i-P) s l ⊗ₖ RareProj (V i) n l)) :
    let M := (HighFill Y (HighPow s x) * K).submatrix (u.word D) (u.word D)
    Tens m (V i) * M * OccupQ P S * RareProj (V i) m l =
      M * OccupQ P S * RareProj (V i) m l := by
  intro M
  have hh : Tens m (V i) * M * HighGate u P (V i) l = M * HighGate u P (V i) l := by
    rw [u.tens]
    unfold M
    dsimp only
    rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv,
      high_merge K _ _ _ _ _ (high_pow_fix s hx) hk]
  rw [Matrix.mul_assoc _ (OccupQ P S),Matrix.mul_assoc _ (OccupQ P S),
    ← u.rare w i l,← Matrix.mul_assoc,hh,Matrix.mul_assoc]

theorem high_fill_cp (z : Z → ℂ) (hz : star z ⬝ᵥ z = 1) (F : CPMap (Z × Y) Y) :
    ∃ G : CPMap (Z × Y) (Z × Y), G.krausSum = F.krausSum ∧
      ∀ k, ∃ i, G.kraus k = HighFill Y z * F.kraus i := by
  refine ⟨⟨F.krausLen,fun k => HighFill Y z * F.kraus k⟩,?_,fun k => ⟨k,rfl⟩⟩
  apply sum_congr rfl
  intro i _
  change (HighFill Y z * F.kraus i)ᴴ * (HighFill Y z * F.kraus i) =
    (F.kraus i)ᴴ * F.kraus i
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (HighFill Y z)ᴴ,
    high_fill_gram Y hz,Matrix.one_mul]

end NoncommutingTargetRates
