import QuantumCommon.WeightExact
import QuantumCommon.Join

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Nonempty ι] [Nonempty τ] {k : ℕ}

/-- Joint changes of register coordinates do not alter the task. -/
theorem optional_reindex (A : Fin 2 → Matrix ι ι ℂ) (e : ι ≃ τ) :
    optionalDelivery k A ↔ optionalDelivery k (fun i => reindex e e (A i)) := by
  unfold optionalDelivery
  apply exists_congr
  intro d
  apply exists_congr
  intro D
  apply and_congr_right
  intro hd
  let _ : Nonempty (Fin d) := ⟨⟨0,hd.1⟩⟩
  rw [memory_rank_iff,memory_rank_iff,rankExact_reindex (e.prodCongr (Equiv.refl (Fin d)))]
  rfl

theorem identical_frames_exact (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0) (n m k : ℕ) :
    optionalDelivery k (pairedPowers X X n m) ↔ n + m + 1 ≤ k := by
  rw [optional_reindex _ (splitWord (Fin 2) n m).symm]
  have e : (fun i => reindex (splitWord (Fin 2) n m).symm
      (splitWord (Fin 2) n m).symm (pairedPowers X X n m i)) =
      fun i => tensorPowerMat (X i) (n+m) := by
    funext i
    exact (tensor_split (X i) n m).symm
  rw [e]
  exact qubit_optional_catalyst_iff X hp ht hne

theorem twoPair_noncommuting : twoPair 0 * twoPair 1 ≠ twoPair 1 * twoPair 0 := by
  obtain ⟨_,_,p,he,hp,hl,_,h01,_⟩ := twoPair_spec
  intro h
  rw [he, orbitDiag] at h
  have hx := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  change (orbitDiag p * twoPair 1) 0 1 = (twoPair 1 * orbitDiag p) 0 1 at hx
  unfold orbitDiag at hx
  rw [diagonal_mul,mul_diagonal,mul_comm (twoPair 1 0 1)] at hx
  exact hl.ne' (Complex.ofReal_injective (mul_right_cancel₀ h01 hx))

theorem identical_pairs_exact (n m k : ℕ) :
    optionalDelivery k (pairedPowers twoPair twoPair n m) ↔ n + m + 1 ≤ k :=
  identical_frames_exact twoPair twoPair_spec.1 twoPair_spec.2.1 twoPair_noncommuting n m k

end QuantumCommon
