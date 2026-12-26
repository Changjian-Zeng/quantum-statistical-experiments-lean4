import QuantumCommon.BinPPTBase

/-! Diagonal intermediaries allow channels which remain completely positive
after transposing the entire input. The alphabet and number of rows are arbitrary. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G L τ : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype L] [DecidableEq L]

theorem binCo_factor {X : τ → Sq I} {Y : τ → Sq G} {w : τ → L → ℂ}
    (h : Exact X (fun i => diagonal (w i))) (g : Exact (fun i => diagonal (w i)) Y) :
    ∃ T U : CPTPMap I G, (∀ A : Sq I, U.apply Aᵀ = T.apply A) ∧
      ∀ i, T.apply (X i) = Y i := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨Ψ,hΨ⟩ := g
  obtain ⟨E,hp,hs,htr⟩ := QuantumErasure.effects_of_channel Φ
  obtain ⟨P,hP⟩ := QuantumErasure.channel_of_effects E hp hs
  have hr : (∑ j, (E j)ᵀ) = 1 := by
    ext a b : 1
    have e := congrArg (fun M : Sq I => M b a) hs
    simpa [Matrix.sum_apply, Matrix.one_apply, eq_comm] using e
  obtain ⟨Q,hQ⟩ := QuantumErasure.channel_of_effects (fun j => (E j)ᵀ)
    (fun j => (hp j).transpose) hr
  refine ⟨Ψ.comp P, Ψ.comp Q, fun A => ?_, fun i => ?_⟩
  · rw [CPTPMap.comp_apply,CPTPMap.comp_apply,hQ,hP]
    apply congrArg Ψ.apply
    apply congrArg diagonal
    funext j
    rw [← transpose_mul,trace_transpose,trace_mul_comm]
  · rw [CPTPMap.comp_apply,hP]
    have he (j : L) : (E j * X i).trace = w i j := by
      rw [htr, hΦ]
      exact diagonal_apply_eq _ _
    rw [funext he]
    exact hΨ i

theorem binCo_sufficient {X Z : Sq I} {Y : Sq G} {u : G → ℂ} (p m : ℕ)
    (hx : IsQuantumState X) (hz : IsQuantumState Z) (hy : IsQuantumState Y)
    (hu : star u ⬝ᵥ u = 1)
    (h : (tensorPowerMat Y m - ((binMiss X Z ^ p : ℝ):ℂ) •
      tensorPowerMat (vecProj u) m).PosSemidef) :
    binPPT (tensorPowerMat X p) (tensorPowerMat Z p)
      (tensorPowerMat Y m) (tensorPowerMat (vecProj u) m) := by
  obtain ⟨_,_,ha,hb⟩ := (binStart_general_power p m hx hz hy hu).mpr h
  obtain ⟨T,U,he,hT⟩ := binCo_factor ha hb
  exact ⟨T,U,he,hT 0,hT 1⟩

end QuantumCommon
