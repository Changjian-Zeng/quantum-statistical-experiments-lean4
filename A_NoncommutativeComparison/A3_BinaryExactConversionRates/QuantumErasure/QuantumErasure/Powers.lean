import QuantumErasure.Gram
import QuantumErasure.Words
import QuantumErasure.Split

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The actual m-fold output states, indexed by complete observation records. -/
def ToCopies (X Y : Matrix ι ι ℂ) (p q : ℝ) (m : ℕ) : Prop :=
  ∃ Φ : CPTPMap ι (Fin m → Fin 3),
    Φ.apply X = tensorPowerMat (diagonal ![1 - (p : ℂ), (p : ℂ), 0]) m ∧
    Φ.apply Y = tensorPowerMat (diagonal ![0, (q : ℂ), 1 - (q : ℂ)]) m

/-- Compress to the all-erasure event and recover entire strings exactly.
The two postprocessings are common channels, independent of the unknown row. -/
theorem copies_iff (X Y : Matrix ι ι ℂ) (p q : ℝ) (m : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ToCopies X Y p q m ↔ Converts X Y (p^m) (q^m) := by
  let x := wordProb ![1-p,p,0] m
  let y := wordProb ![0,q,1-q] m
  let d : Fin m → Fin 3 := fun _ => 1
  obtain ⟨hx,hy,sx,sy,hd,ex,ey⟩ := word_data p q m hp hp' hq hq'
  obtain ⟨⟨Φ, hΦx, hΦy⟩, ⟨Ψ, hΨx, hΨy⟩⟩ :=
    split_equiv x y d hx hy sx sy hd
      (by change x d = p^m at ex; rw [ex]; exact pow_le_one₀ hp hp')
      (by change y d = q^m at ey; rw [ey]; exact pow_le_one₀ hq hq')
  have ea : (fun j : Fin 3 => ((![1-p,p,0] j : ℝ) : ℂ)) = ![1-(p:ℂ),(p:ℂ),0] := by
    funext j
    fin_cases j <;> simp
  have eb : (fun j : Fin 3 => ((![0,q,1-q] j : ℝ) : ℂ)) = ![0,(q:ℂ),1-(q:ℂ)] := by
    funext j
    fin_cases j <;> simp
  unfold ToCopies Converts
  change x d = p^m at ex
  change y d = q^m at ey
  rw [← ea, ← eb, word_diag, word_diag, ← ex, ← ey]
  constructor
  · rintro ⟨Λ, h0, h1⟩
    exact ⟨Φ.comp Λ, by rw [CPTPMap.comp_apply, h0]; exact hΦx,
      by rw [CPTPMap.comp_apply, h1]; exact hΦy⟩
  · rintro ⟨Λ, h0, h1⟩
    exact ⟨Ψ.comp Λ, by rw [CPTPMap.comp_apply, h0]; exact hΨx,
      by rw [CPTPMap.comp_apply, h1]; exact hΨy⟩

/-- Finite-block erasure criterion on the original binary experiment.
No support bases, faithfulness or promise of a pre-existing measurement. -/
theorem finite_block_iff (X : BinaryExperiment ι) (p q : ℝ) (n m : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ToCopies (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n) p q m ↔
    FailureGram (CFC.sqrt (tensorPowerMat X.state0 n)) (CFC.sqrt (tensorPowerMat X.state1 n))
      (p^m) (q^m) := by
  rw [copies_iff _ _ _ _ _ hp hp' hq hq']
  exact states_iff (tensorPowerMat_isQuantumState X.h0 n)
    (tensorPowerMat_isQuantumState X.h1 n) _ _ (pow_le_one₀ hp hp') (pow_le_one₀ hq hq')

end QuantumErasure
