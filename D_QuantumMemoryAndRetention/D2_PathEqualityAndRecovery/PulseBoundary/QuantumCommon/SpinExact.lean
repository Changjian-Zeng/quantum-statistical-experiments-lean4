import QuantumCommon.SpinMaster
import QuantumCommon.SpinImageRotate
import QuantumCommon.SpinPairBasis

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


def spinSecond (p c s : ℝ) (n : ℕ) :=
  spinTurn c s n * spinRecord p n * (spinTurn c s n)ᴴ

def spinPairExact (X Y : Matrix (Fin 2) (Fin 2) ℂ) (p q c s : ℝ) (n : ℕ) : Prop :=
  ∃ Φ : CPTPMap (Fin n → Fin 2) (spinSpace n),
  ∃ Ψ : CPTPMap (spinSpace n) (Fin n → Fin 2),
    Φ.apply (tensorPowerMat X n) = spinRecord p n ∧
    Ψ.apply (spinRecord p n) = tensorPowerMat X n ∧
    Φ.apply (tensorPowerMat Y n) = spinSecond q c s n ∧
    Ψ.apply (spinSecond q c s n) = tensorPowerMat Y n

theorem spin_pair_change {X Y W : Matrix (Fin 2) (Fin 2) ℂ} {p q c s : ℝ}
    (hw : Wᴴ * W = 1) (hu : c^2+s^2=1)
    (hx : X = W * spinDiag p 1 * Wᴴ)
    (hy : Y = W * (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) * Wᴴ)
    (n : ℕ) : spinPairExact X Y p q c s n := by
  obtain ⟨Φ,Ψ,h⟩ := spin_master n W hw
  have h₁ := h _ (spin_acts_diag p).1
  have he : (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ)ᴴ =
      spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (spin_acts_diag q).1, Matrix.mul_assoc]
  have h₂ := h _ he
  rw [spin_image_diag,← hx] at h₁
  rw [spin_image_rotate _ _ n (spin_bits_unit hu), spin_image_diag, spin_action_bits,← hy] at h₂
  exact ⟨Φ,Ψ,h₁.1,h₁.2,h₂⟩

theorem spin_pair_exact (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    :
    ∃ p q c s : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧ 0 ≤ q ∧ q ≤ 1/2 ∧ 0 ≤ c ∧ 0 ≤ s ∧
      c^2+s^2=1 ∧ ∀ n, spinPairExact X Y p q c s n := by
  obtain ⟨W,p,q,c,s,hw,hp,hp',hq,hq',hc,hs,hu,hx',hy'⟩ :=
    spin_pair_basis X Y hx hy
  exact ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,spin_pair_change hw hu hx' hy'⟩

theorem spin_pair_strict (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q c s : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧ 0 < c ∧ 0 < s ∧
      c^2+s^2=1 ∧ ∀ n, spinPairExact X Y p q c s n := by
  obtain ⟨W,p,q,c,s,hw,hp,hp',hq,hq',hc,hs,hu,hx',hy'⟩ :=
    spin_pair_interior X Y hx hy hX hY hne
  exact ⟨p,q,c,s,hp,hp',hq,hq',hc,hs,hu,spin_pair_change hw hu hx' hy'⟩

end QuantumCommon
