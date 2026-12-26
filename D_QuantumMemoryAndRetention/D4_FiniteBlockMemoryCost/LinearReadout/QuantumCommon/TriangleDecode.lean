import QuantumCommon.TriangleRead
import QuantumCommon.PairBorn

/-! One fixed family of two-dimensional outputs realizes every stochastic processing
of the detailed law after the requested isometries have been supplied. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem triangle_decode {d : ℕ} {F : Type} [Fintype F] [DecidableEq F]
    (K : Fin d → Fin d → Matrix (Fin 2) F ℂ) (w : Fin d → F → ℂ)
    (hk : instrumentComplete K w) :
    ∃ A : ((Fin d × Fin d) ⊕ Fin d) → Matrix (Fin 2) F ℂ,
      (∑ t, (A t)ᴴ * A t = 1) ∧ ∀ (I O : Type) [Fintype I] [Fintype O]
      (V : Fin d → Fin d → Matrix O (Fin 2) ℂ)
      (k : I → (((Fin d × Fin d) × O) ⊕ Fin d) → ℝ),
      (∀ i j, (V i j)ᴴ * V i j = 1) → (∀ i t, 0 ≤ k i t) → (∀ t, ∑ i, k i t = 1) →
        ∃ M : ((Fin d × Fin d) ⊕ Fin d) → I → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ t i, (M t i).PosSemidef) ∧ (∀ t, ∑ i, M t i = 1) ∧
          ∀ (P : Matrix F F ℂ) (i : I),
            (∑ t, testRow (M t) (A t * P * (A t)ᴴ) i) =
              ∑ t, k i t * bornLaw P K w V t := by
  choose L hL using fun j => triangle_embed (w j)
  let A : ((Fin d × Fin d) ⊕ Fin d) → Matrix (Fin 2) F ℂ :=
    Sum.elim (fun z => K z.1 z.2) L
  refine ⟨A,?_,?_⟩
  · simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, A, Sum.elim_inl,
      Sum.elim_inr, hL] using (show (∑ i, ∑ j, (K i j)ᴴ * K i j) + ∑ i, vecProj (w i) = 1 from hk)
  intro I O instI instO V k hV hn hs
  choose B hb sb eb using fun z : Fin d × Fin d => triangle_measure (V z.1 z.2)
    (fun i t => k i (.inl (z,t))) (hV _ _) (fun i t => hn i _) (fun t => hs _)
  choose C hc sc ec using fun j : Fin d => triangle_private
    (fun i => k i (.inr j)) (fun i => hn i _) (hs _)
  refine ⟨Sum.elim B C, ?_, ?_, ?_⟩
  · rintro (z|j)
    · exact hb z
    · exact hc j
  · rintro (z|j)
    · exact sb z
    · exact sc j
  intro P i
  have ht (j : Fin d) : (L j * (P * (L j)ᴴ)).trace = (vecProj (w j) * P).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hL]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, A, Sum.elim_inl, Sum.elim_inr,
    eb, ec, ht, bornLaw, riskJoin, conjTranspose_mul, Matrix.mul_assoc]

end QuantumCommon
