import QuantumCommon.PairedLayer

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open CatalystCenterPetz
open scoped Kronecker
variable {N k : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] {X P K : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}
  {L : Matrix τ τ ℂ}

/-- A certificate using only matrix equations. The second embedding is
allowed to be scaled. Neither an inverse of a singular matrix nor a choice
of Kraus operators occurs in the certificate. -/
def pairedLayer (Y S : Fin 2 → Matrix ι ι ℂ) (U Z : Fin 2 → Matrix ι τ ℂ)
    (c : ℂ) : Prop :=
  (∀ i, (S i).IsHermitian ∧ S i * Y i = Y i ∧ ∃ D, Y i * D = S i) ∧
  (U 0)ᴴ * U 0 = 1 ∧ S 1 * U 0 = U 1 ∧ (∀ i, Y i * Z i = U i) ∧
  (S 0 * S 1 * S 0) * U 0 = c • U 0 ∧
  ∀ V : Matrix ι τ ℂ, (S 0 * S 1 * S 0) * V = c • V → U 0 * ((U 0)ᴴ * V) = V

variable {Y S : Fin 2 → Matrix ι ι ℂ} {U Z : Fin 2 → Matrix ι τ ℂ} {c : ℂ}

omit [DecidableEq ι] in
theorem paired_restriction (hp : pairedLayer Y S U Z c)
    (hy : ∀ i, (Y i).IsHermitian) (hk : K.IsHermitian)
    (hc : ∀ i, K * Y i = Y i * K) (i : Fin 2) :
    ((U 0)ᴴ * K * U 0) * ((U i)ᴴ * Z i) = ((U i)ᴴ * Z i) * ((U 0)ᴴ * K * U 0) := by
  obtain ⟨hs,_,hu,hz,he,hf⟩ := hp
  have hd (j) : Commute K (S j) :=
    layer_support_commute (hs j).1 hk (hc j) (hs j).2.1 (hs j).2.2
  have ht := layer_invariant he hf (((hd 0).mul_right (hd 1)).mul_right (hd 0)).eq
  apply layer_compress_commute (hy i) hk _ (hc i) (hz i)
  · fin_cases i
    · exact ht
    · change K * U 1 = U 1 * ((U 0)ᴴ * K * U 0)
      rw [← hu, ← Matrix.mul_assoc, (hd 1).eq, Matrix.mul_assoc, ht]
      simp only [Matrix.mul_assoc]
  · simp only [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,hk.eq,Matrix.mul_assoc]


/-- Use projections from the input commutant, not the original Kraus
operators, which need not commute with the rows. -/
theorem memory_projections [Nonempty ι] {σ : Type} (X : σ → Matrix ι ι ℂ)
    (hx : ∀ i, (X i).PosSemidef) (h : ViaMemory k X X) :
    ∃ m, ∃ A : Fin m → Matrix ι ι ℂ, (∑ j, A j = 1) ∧ (∀ j, (A j).rank ≤ k) ∧
      (∀ j, (A j).IsHermitian) ∧ (∀ j, A j * A j = A j) ∧ ∀ j i, A j * X i = X i * A j := by
  let e := Fintype.equivFin ι
  let Q := fun i => reindex e e (X i)
  obtain ⟨T,ht⟩ := exact_memory_width X hx
  let A := fun j => (T.p j).submatrix e e
  have hm := (ht k).mp h
  unfold blockWidth at hm
  rw [Finset.sup_le_iff] at hm
  refine ⟨T.m,A,?_,fun j => (rank_submatrix_le (T.p j) e e).trans (hm j (Finset.mem_univ j)),
    fun j => ?_,fun j => ?_,fun j i => ?_⟩
  · have ha := congrArg (fun B => B.submatrix e e) T.p_sum
    rw [submatrix_one_equiv] at ha
    rw [← ha]
    ext i j
    simp only [A,Matrix.sum_apply,submatrix_apply]
  · change (A j)ᴴ = A j
    simp only [A,conjTranspose_submatrix,show (T.p j)ᴴ = T.p j from (T.p_min j).1.2.1]
  · simp only [A,submatrix_mul_equiv,(T.p_min j).1.2.2]
  · have he : (Q i).submatrix e e = X i := by ext a b; simp [Q,reindex_apply]
    have hc : T.p j * Q i = Q i * T.p j := (T.p_min j).1.1 i
    rw [← he]
    simp only [A,submatrix_mul_equiv,hc]

theorem paired_rank [Nonempty ι] (hy : ∀ i, (Y i).PosSemidef)
    (hp : pairedLayer Y S U Z c) (h : ViaMemory k Y Y) :
    RankExact k (fun i => (U i)ᴴ * Z i) (fun i => (U i)ᴴ * Z i) := by
  have hh (i) := (hy i).isHermitian
  obtain ⟨m,K,hu,hr,hk,_,hc⟩ := memory_projections Y hy h
  let A := fun j => (U 0)ᴴ * K j * U 0
  have ha : ∑ j, A j = 1 := by
    unfold A
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hu, Matrix.mul_one,hp.2.1]
  refine rankExact_normalize _ A ?_ ?_ ?_ ?_
  · intro x hn
    by_contra! hz
    apply hn
    calc
      x = (∑ j, A j) *ᵥ x := by rw [ha,one_mulVec]
      _ = 0 := by rw [sum_mulVec];exact Finset.sum_eq_zero (fun j _ => hz j)
  · exact fun j => (memory_factor_rank _ _ _).trans (hr j)
  · intro i
    rw [← hp.2.2.2.1 i]
    simp only [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,(hh i).eq,Matrix.mul_assoc]
  · exact fun j => paired_restriction hp hh (hk j) (hc j)


end QuantumCommon
