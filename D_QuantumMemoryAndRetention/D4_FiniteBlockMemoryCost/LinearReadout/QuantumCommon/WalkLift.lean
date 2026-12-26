import QuantumCommon.PairedBranch

/-! Compress a small-rank resolution along a common isometry.
Only the resolution terms must commute with the image projection. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker
variable {σ : Type} {r d a k m : ℕ}

theorem walk_lift {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    [Nonempty τ] (Y : σ → Matrix ι ι ℂ) (Z : Matrix ι τ ℂ) (L : Fin r → Matrix ι ι ℂ)
    (hz : Zᴴ * Z = 1) (hy : ∀ i, (Y i).IsHermitian) (hs : ∑ j, L j = 1)
    (hr : ∀ j, (L j).rank ≤ k) (hc : ∀ j i, L j * Y i = Y i * L j)
    (hp : ∀ j, L j * (Z * Zᴴ) = (Z * Zᴴ) * L j) :
    ViaMemory k (fun i => Zᴴ * Y i * Z) (fun i => Zᴴ * Y i * Z) := by
  let K := fun j => Zᴴ * L j * Z
  have hsum : ∑ j, K j = 1 := by
    unfold K
    rw [← Matrix.sum_mul, ← Matrix.mul_sum,hs,Matrix.mul_one,hz]
  apply (memory_rank_iff _ _ _).mpr
  apply rankExact_normalize _ K
  · intro x hx
    by_contra! h
    have h' : (∑ j, K j) *ᵥ x = 0 := by
      rw [Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => h j
    rw [hsum,Matrix.one_mulVec] at h'
    exact hx h'
  · exact fun j => (memory_factor_rank _ _ _).trans (hr j)
  · intro i
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,(hy i).eq,Matrix.mul_assoc]
  · intro j i
    have h₁ : Zᴴ * L j * (Z * Zᴴ) = Zᴴ * L j := by
      rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.one_mul]
    have h₂ : (Z * Zᴴ) * (L j * Z) = L j * Z := by
      rw [← Matrix.mul_assoc,← hp,Matrix.mul_assoc,Matrix.mul_assoc,hz,Matrix.mul_one]
    calc
      K j * (Zᴴ * Y i * Z) = (Zᴴ * L j * (Z * Zᴴ)) * (Y i * Z) := by
        simp only [K,Matrix.mul_assoc]
      _ = Zᴴ * (Y i * (L j * Z)) := by
        rw [h₁,Matrix.mul_assoc,← Matrix.mul_assoc (L j),hc,Matrix.mul_assoc]
      _ = Zᴴ * (Y i * ((Z * Zᴴ) * (L j * Z))) := by rw [h₂]
      _ = Zᴴ * Y i * Z * K j := by simp only [K,Matrix.mul_assoc]

theorem walk_aux [NeZero d] [NeZero m]
    (Y : σ → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (V : Matrix (Fin a) (Fin m) ℂ) (L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (hv : Vᴴ * V = 1) (hy : ∀ i, (Y i).IsHermitian) (hs : ∑ j, L j = 1)
    (hr : ∀ j, (L j).rank ≤ k) (hc : ∀ j i, L j * Y i = Y i * L j)
    (hp : ∀ j, let Z := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V
               L j * (Z * Zᴴ) = (Z * Zᴴ) * L j) :
    let Z := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V
    ViaMemory k (fun i => Zᴴ * Y i * Z) (fun i => Zᴴ * Y i * Z) := by
  let Z := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V
  have hz : Zᴴ * Z = 1 := by
    unfold Z
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,hv,one_kronecker_one]
  exact walk_lift Y Z L hz hy hs hr hc hp

end QuantumCommon
