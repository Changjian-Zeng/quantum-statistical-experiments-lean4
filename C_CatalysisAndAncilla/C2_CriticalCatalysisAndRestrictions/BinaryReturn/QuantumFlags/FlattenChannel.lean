import QuantumFlags.CycleStates
import QuantumFlags.ChannelOps

/-! Connecting a channel on words with the finite-ordinal tensor convention. -/
noncomputable section
namespace QuantumFlags
open Matrix ZeroInterDuality
variable {I O : Type} {d m : ℕ}

/-- One choice of coordinates works simultaneously for all matrices. -/
theorem word_coordinates (e : Fin d ≃ I) (k : ℕ) :
    ∃ f : Fin (d^k) ≃ (Fin k → I), ∀ (X : Matrix I I ℂ) i j,
      matTensorPow (X.submatrix e e) k i j = wordMatrix k X (f i) (f j) := by
  induction k with
  | zero =>
    let _ : Unique (Fin (d^0)) := by rw [pow_zero]; infer_instance
    let f : Fin (d^0) ≃ (Fin 0 → I) := Equiv.ofUnique _ _
    refine ⟨f, fun X i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp [matTensorPow, wordMatrix]
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    let f : Fin (d^(k+1)) ≃ (Fin (k+1) → I) :=
      (((@finProdFinEquiv (d^k) d).symm.trans (Equiv.prodComm _ _)).trans
        (Equiv.prodCongr e g)).trans (Fin.consEquiv (fun _ => I))
    refine ⟨f, fun X i j => ?_⟩
    rw [matTensorPow]
    change (matTensorPow (X.submatrix e e) k ⊗ₘ X.submatrix e e)
      (show Fin (d^k*d) from i) (show Fin (d^k*d) from j) =
        wordMatrix (k+1) X (Fin.cons (e ((@finProdFinEquiv (d^k) d).symm i).2)
          (g ((@finProdFinEquiv (d^k) d).symm i).1))
          (Fin.cons (e ((@finProdFinEquiv (d^k) d).symm j).2)
          (g ((@finProdFinEquiv (d^k) d).symm j).1))
    rw [matTensor_apply, hg, Matrix.submatrix_apply]
    simp [wordMatrix, Fin.prod_univ_succ, mul_comm]

theorem finite_pair_channel {X Y : Matrix (Fin d) (Fin d) ℂ}
    {U V : Matrix (Fin m) (Fin m) ℂ} (h : CommonChannel X Y U V) :
    ∃ Φ : CPTPMap d m, Φ.apply X = U ∧ Φ.apply Y = V := by
  obtain ⟨R, _, K, tp, hl, hr⟩ := h
  let e := (Fintype.equivFin R).symm
  refine ⟨⟨Fintype.card R, fun i => K (e i), ?_⟩, ?_, ?_⟩
  · exact (e.sum_comp (fun r => (K r)ᴴ * K r)).trans tp
  · exact (e.sum_comp (fun r => K r * X * (K r)ᴴ)).trans hl
  · exact (e.sum_comp (fun r => K r * Y * (K r)ᴴ)).trans hr

theorem flat_exact [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (e : Fin d ≃ I) (f : Fin m ≃ O)
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (n k : ℕ)
    (h : CommonChannel (wordMatrix n X) (wordMatrix n Y) (wordMatrix k U) (wordMatrix k V)) :
    ExactConvertible (expTensorPow (flatExperiment e X Y) n)
      (expTensorPow (flatExperiment f U V) k) := by
  obtain ⟨p, hp⟩ := word_coordinates e n
  obtain ⟨q, hq⟩ := word_coordinates f k
  have pre : CommonChannel (matTensorPow (X.submatrix e e) n) (matTensorPow (Y.submatrix e e) n)
      (wordMatrix n X) (wordMatrix n Y) := channel_reindex p (hp X) (hp Y)
  have post : CommonChannel (wordMatrix k U) (wordMatrix k V)
      (matTensorPow (U.submatrix f f) k) (matTensorPow (V.submatrix f f) k) := by
    apply channel_reindex q.symm <;> intros <;> rw [hq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨Φ, l, r⟩ := finite_pair_channel (channel_comp (channel_comp pre h) post)
  refine ⟨Φ, fun i => ?_⟩
  fin_cases i
  · exact l
  · exact r

end QuantumFlags
