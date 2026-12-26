import WeakPath
import QuantumCommon.BinFlagProjection
import QuantumCommon.Joint

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I G D E F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem gram_two [Nonempty G] {r : ℕ} (A : Fin 2 → Matrix I F ℂ)
    (B : Fin r → Fin 2 → Matrix G F ℂ)
    (e : ∀ i j, (∑ k, (B k i)ᴴ * B k j) = (A i)ᴴ * A j) :
    Exact (fun i => A i * (A i)ᴴ) (fun i => ∑ k, B k i * (B k i)ᴴ) := by
  apply (unrestricted_iff _ _).mpr
  apply (joint_gram_iff (δ := fun _ => F) _ Fintype.card_pos A _).mpr
  refine ⟨r,fun k => assemble (δ := fun _ => F) (B k),
    fun _ => rank_le_card_height _,?_,fun _ => rfl⟩
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [Matrix.sum_apply]
  have h := congrArg (fun M : Sq F => M a b) (e i j)
  rw [Matrix.sum_apply] at h
  exact h

omit [Fintype F] [DecidableEq F] in
theorem gram_map (T : CPTPMap I G) (A B : Matrix I F ℂ) :
    (∑ k, (T.kraus k * A)ᴴ * (T.kraus k * B)) = Aᴴ * B := by
  simp only [conjTranspose_mul,← Matrix.mul_assoc]
  rw [← Matrix.sum_mul]
  simp only [Matrix.mul_assoc Aᴴ,← Matrix.mul_sum,T.trace_preserving,Matrix.mul_one]

omit [Fintype F] [DecidableEq F] [DecidableEq E] [DecidableEq D] in
theorem gram_rescale {P Q : Sq D} {J L : Matrix E D ℂ} {A B : Matrix (I × D) F ℂ}
    {t : ℝ} (hp : P.IsHermitian) (c : Jᴴ * L = t • (P*Q))
    (a : ((1:Sq I) ⊗ₖ P) * A = A) (b : ((1:Sq I) ⊗ₖ Q) * B = B) :
    (((1:Sq I) ⊗ₖ J)*A)ᴴ * (((1:Sq I) ⊗ₖ L)*B) = t • (Aᴴ * B) := by
  have p := congrArg Matrix.conjTranspose a
  rw [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,hp.eq] at p
  have e : (1:Sq I) ⊗ₖ (P*Q) = ((1:Sq I) ⊗ₖ P) * ((1:Sq I) ⊗ₖ Q) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
  rw [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ B,← mul_kronecker_mul,Matrix.one_mul,c,kronecker_smul,
    Matrix.smul_mul,Matrix.mul_smul,e,Matrix.mul_assoc _ _ B,b,← Matrix.mul_assoc,p]

variable {K : Fin 2 → Sq D}

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
theorem gram_pair (U : Fin 2 → Matrix E D ℂ) (u : ∀ i, (U i)ᴴ * U i = 1)
    (t : ℝ) (c : (U 0)ᴴ * U 1 = t • (binFlagProj (K 0) * binFlagProj (K 1)))
    (i j : Fin 2) {A B : Matrix (I × D) F ℂ}
    (a : ((1:Sq I) ⊗ₖ binFlagProj (K i)) * A = A)
    (b : ((1:Sq I) ⊗ₖ binFlagProj (K j)) * B = B) :
    (((1:Sq I) ⊗ₖ U i)*A)ᴴ * (((1:Sq I) ⊗ₖ U j)*B) =
      (if i = j then 1 else t) • (Aᴴ * B) := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,one_smul,conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,
      Matrix.mul_assoc,← Matrix.mul_assoc _ _ B,← mul_kronecker_mul,Matrix.one_mul,u,
      one_kronecker_one,Matrix.one_mul]
  · rw [ite_eq_right h]
    refine gram_rescale (binFlagProj_effect _).1.1 ?_ a b
    have d := congrArg Matrix.conjTranspose c
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,star_trivial,
      conjTranspose_mul,(binFlagProj_effect _).1.1.eq,(binFlagProj_effect _).1.1.eq] at d
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact c
    · exact d
    · exact (h rfl).elim

end ArcRates
#print axioms ArcRates.gram_two
#print axioms ArcRates.gram_map
#print axioms ArcRates.gram_rescale
#print axioms ArcRates.gram_pair
