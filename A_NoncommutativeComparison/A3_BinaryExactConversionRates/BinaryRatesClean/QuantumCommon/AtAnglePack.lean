import QuantumCommon.AtAngleSupport
import QuantumCommon.AtAngleSource
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I D α β : Type} [Fintype I] [Fintype D]

structure AtAngleTags (Z s : Fin 2 → Sq I) (P : Fin 2 → D → Sq I)
    (E : D → Sq I) (v : Fin 2 → D → ℝ) (c : D → ℝ) : Prop where
  hs : ∀ i, (s i).IsHermitian
  hd : ∀ i, s i * s i = s i
  hsZ : ∀ i, s i * Z i = Z i
  ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g)
  hP : ∀ i g, P i g ≤ s i
  hv : ∀ i g, P i g * Z i = (v i g:ℂ) • P i g
  hpart : s 0 * s 1 = ∑ g, (c g:ℂ) • atAngleU (E g) (P 1 g) (c g)
  hpos : ∀ i g, 0 < v i g
  hweight : ∀ i g, (v i g:ℂ) • P i g ≤ Z i

theorem AtAngleTags.nonempty {Z s : Fin 2 → Sq I} {P : Fin 2 → D → Sq I}
    {E : D → Sq I} {v : Fin 2 → D → ℝ} {c : D → ℝ}
    (h : AtAngleTags Z s P E v c) (hZ : ∀ i, IsQuantumState (Z i))
    (hne : Z 0 * Z 1 ≠ 0) : Nonempty D := by
  by_contra hh
  have : IsEmpty D := not_nonempty_iff.mp hh
  have he := h.hpart
  rw [Fintype.sum_empty] at he
  have hz : Z 0 * s 0 = Z 0 := by
    simpa only [conjTranspose_mul, (hZ 0).1.isHermitian.eq, (h.hs 0).eq] using
      congrArg Matrix.conjTranspose (h.hsZ 0)
  apply hne
  rw [← hz, ← h.hsZ 1, Matrix.mul_assoc, ← Matrix.mul_assoc (s 0), he,
    Matrix.zero_mul, Matrix.mul_zero]

variable [Fintype α] [Fintype β] {γ : α × β → Type} [∀ z, Fintype (γ z)]
  {Z : Fin 2 → Sq I} {l : α → ℝ} {m : β → ℝ} {P : α → Sq I} {Q : β → Sq I}
  {w : (z : α × β) → γ z → ℝ} {B : (z : α × β) → γ z → Sq I}

theorem atAngle_pack (hP : AtSpectrum (Z 0) l P) (hQ : AtSpectrum (Z 1) m Q)
    (hB : ∀ z, AtSpectrum (P z.1 * Q z.2 * P z.1) (w z) (B z)) :
    ∃ (s : Fin 2 → Sq I) (T : Fin 2 → (Σ z, γ z) → Sq I) (E : (Σ z, γ z) → Sq I)
      (v : Fin 2 → (Σ z, γ z) → ℝ) (c : (Σ z, γ z) → ℝ), AtAngleTags Z s T E v c := by
  let s : Fin 2 → Sq I := ![∑ i, P i, ∑ j, Q j]
  let T : Fin 2 → (Σ z, γ z) → Sq I := ![fun g => P g.1.1, fun g => Q g.1.2]
  let E : (Σ z, γ z) → Sq I := fun g => B g.1 g.2
  let v : Fin 2 → (Σ z, γ z) → ℝ := ![fun g => l g.1.1, fun g => m g.1.2]
  let c : (Σ z, γ z) → ℝ := fun g => Real.sqrt (w g.1 g.2)
  refine ⟨s,T,E,v,c,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact hP.sumH
    · exact hQ.sumH
  · intro i; fin_cases i
    · exact hP.sum2
    · exact hQ.sum2
  · intro i; fin_cases i
    · exact hP.support
    · exact hQ.support
  · intro g
    exact (hB g.1).angle (hP.herm _) (hP.idem _) (hQ.herm _) (hQ.idem _) g.2
  · intro i g; fin_cases i
    · exact hP.le_sum _
    · exact hQ.le_sum _
  · intro i g; fin_cases i
    · exact hP.eigR _
    · exact hQ.eigR _
  · rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    change (∑ i, P i) * (∑ j, Q j) = _
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ((hB (i,j)).sumU (hP.herm i) (hP.idem i) (hQ.herm j) (hQ.idem j)).symm
  · intro i g; fin_cases i
    · exact hP.pos _
    · exact hQ.pos _
  · intro i g; fin_cases i
    · exact hP.weight_le _
    · exact hQ.weight_le _

end QuantumCommon
