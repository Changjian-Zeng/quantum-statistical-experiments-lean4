import WeakGramRules
import SupportRateNormalizeCols

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G D E F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype F]

omit [Fintype E] [DecidableEq E] [DecidableEq D] in
theorem normalize_outer {X : Sq I} {K : Sq D} {A : Matrix (I × D) F ℂ}
    (U : Matrix E D ℂ) (e : A * Aᴴ = X ⊗ₖ K) :
    (((1:Sq I) ⊗ₖ U) * A) * (((1:Sq I) ⊗ₖ U) * A)ᴴ = X ⊗ₖ (U*K*Uᴴ) := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ A,e,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

omit [Fintype E] [DecidableEq E] [DecidableEq D] in
theorem normalize_sum {J : Type} [Fintype J] {X : Sq I} {K : Sq D}
    {A : J → Matrix (I × D) F ℂ} (U : Matrix E D ℂ) (e : ∑ j, A j * (A j)ᴴ = X ⊗ₖ K) :
    (∑ j, (((1:Sq I) ⊗ₖ U) * A j) * (((1:Sq I) ⊗ₖ U) * A j)ᴴ) = X ⊗ₖ (U*K*Uᴴ) := by
  simp_rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc ((1:Sq I) ⊗ₖ U) (A _) (A _)ᴴ]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,e,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem normalize_exact {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {K : Fin 2 → Sq D}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i))
    (U : Fin 2 → Matrix E D ℂ) (u : ∀ i, (U i)ᴴ * U i = 1)
    (t : ℝ) (c : (U 0)ᴴ * U 1 = t • (binFlagProj (K 0) * binFlagProj (K 1)))
    (p : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :
    Exact (fun i => X i ⊗ₖ (U i * K i * (U i)ᴴ)) (fun i => Y i ⊗ₖ (U i * K i * (U i)ᴴ)) := by
  have : Nonempty (G × E) := by
    by_contra! e
    have tr : (Y 0 ⊗ₖ (U 0 * K 0 * (U 0)ᴴ)).trace = 1 := by
      rw [trace_kronecker,trace_mul_cycle,u,Matrix.one_mul,(hy 0).2,(hk 0).2,one_mul]
    simp [Matrix.trace] at tr
  obtain ⟨T,q⟩ := p
  let A := fun i => CFC.sqrt (X i ⊗ₖ K i)
  have eq (i) : A i * (A i)ᴴ = X i ⊗ₖ K i := by
    unfold A
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ ((hx i).1.kronecker (hk i).1).nonneg]
  let B := fun k i => T.kraus k * A i
  have b (i) : (∑ k, B k i * (B k i)ᴴ) = Y i ⊗ₖ K i := by
    calc
      _ = T.apply (A i * (A i)ᴴ) := by simp only [B,CPTPMap.apply,CPMap.apply,
        conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [eq]; exact q i
  let C := fun i => ((1:Sq I) ⊗ₖ U i) * A i
  let L := fun k i => ((1:Sq G) ⊗ₖ U i) * B k i
  have g (i j) : (∑ k, (L k i)ᴴ * L k j) = (C i)ᴴ * C j := by
    have w (k) : (L k i)ᴴ * L k j = (if i=j then 1 else t) • ((B k i)ᴴ * B k j) :=
      gram_pair U u t c i j (normalize_cols (A := fun k => B k i) (b i) k)
        (normalize_cols (A := fun k => B k j) (b j) k)
    simp_rw [w]
    rw [← Finset.smul_sum,show (∑ k, (B k i)ᴴ * B k j) = (A i)ᴴ * A j from gram_map T _ _]
    exact (gram_pair U u t c i j (normalize_col (eq i)) (normalize_col (eq j))).symm
  have a (i) : C i * (C i)ᴴ = X i ⊗ₖ (U i * K i * (U i)ᴴ) :=
    normalize_outer (U i) (eq i)
  have r (i) : (∑ k, L k i * (L k i)ᴴ) = Y i ⊗ₖ (U i * K i * (U i)ᴴ) :=
    normalize_sum (A := fun k => B k i) (U i) (b i)
  simpa only [a,r] using gram_two C L g

end ArcRates
#print axioms ArcRates.normalize_outer
#print axioms ArcRates.normalize_sum
#print axioms ArcRates.normalize_exact
