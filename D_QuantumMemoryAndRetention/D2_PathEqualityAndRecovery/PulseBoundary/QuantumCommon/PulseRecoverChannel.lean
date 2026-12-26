import QuantumCommon.PulseRecoverStar

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}

variable {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}

theorem pulse_recover_channel (hσ : σ.PosDef)
    (hs : ∀ V ∈ G, σ * V.2 = V.2 * σ)
    (hm : ∀ X, ∃ V ∈ G, V.2 = T X)
    (ht : ∀ X, ∀ V ∈ G, trace (T X * V.2 * σ) = trace (X * V.1)) (hc : (choiOnPairs T).PosSemidef) :
    ∃ Φ : CPTPMap ι κ, Φ.krausLen = Fintype.card (ι × κ) ∧
      ∀ X, Φ.apply X = T X * σ := by
  let R : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ :=
    { toFun := fun X => T X * σ
      map_add' := by intro X Y; rw [map_add,Matrix.add_mul]
      map_smul' := by intro c X; rw [map_smul,Matrix.smul_mul];rfl }
  have htr (X : Matrix ι ι ℂ) : (R X).trace = X.trace := by
    have h := ht X 1 G.one_mem
    change trace (T X * 1 * σ) = trace (X * 1) at h
    rw [Matrix.mul_one,Matrix.mul_one] at h
    exact h
  let S := (1 : Matrix ι ι ℂ) ⊗ₖ σ
  have hs' : S.PosDef := Matrix.PosDef.one.kronecker hσ
  have he : choiOnPairs R = choiOnPairs T * S := by
    apply pulse_block_ext
    intro i j
    unfold S
    rw [pulse_block_right]
    rfl
  have hcom : Commute (choiOnPairs T) S := by
    apply pulse_block_ext
    intro i j
    unfold S
    rw [pulse_block_right,pulse_block_left]
    change T (single i j 1) * σ = σ * T (single i j 1)
    obtain ⟨V,hv,hv'⟩ := hm (single i j 1)
    rw [← hv', hs V hv]
  apply kraus_of_choi_psd R htr
  rw [he]
  exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hc.nonneg hs'.posSemidef.nonneg hcom)

theorem pulse_recover_rows (hσ : σ.PosDef)
    (he : ∀ V ∈ G, trace (ρ*V.1) = trace (σ*V.2))
    (hm : ∀ X, ∃ V ∈ G, V.2 = T X)
    (ht : ∀ X, ∀ V ∈ G, trace (T X * V.2 * σ) = trace (X * V.1)) (W) (hw : W ∈ G) :
    T (ρ*W.1) = W.2 := by
  obtain ⟨U,hu,hu'⟩ := hm (ρ*W.1)
  rw [← hu']
  apply pulse_recover_unique G hσ hu hw
  intro V hv
  rw [hu',ht _ _ hv,Matrix.mul_assoc,trace_mul_comm (W.2 * V.2)]
  exact he (W*V) (G.mul_mem hw hv)

end QuantumCommon
