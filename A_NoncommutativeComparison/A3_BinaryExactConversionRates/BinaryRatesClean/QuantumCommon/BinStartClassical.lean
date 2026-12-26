import QuantumCommon.BinStartPure
import QuantumCommon.BinStartAuto

/-! Every finite classical intermediate is subject to the same threshold.
    The target on the second row must be pure for this reduction. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Finset
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I G T : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
theorem binStart_group {X Z : Sq I} {Y : Sq G} {u : G → ℂ}
    (hx : IsQuantumState X) (hz : IsQuantumState Z) (hu : star u ⬝ᵥ u = 1)
    (E : T → Sq I) (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1)
    (R : T → Sq G) (hr : ∀ i, IsQuantumState (R i))
    (h₀ : ∑ i, (E i * X).trace • R i = Y)
    (h₁ : ∑ i, (E i * Z).trace • R i = vecProj u) :
    ∃ D : Sq I, BinaryEffect D ∧ (D * Z).trace = 0 ∧
      (Y - ((1-D) * X).trace • vecProj u).PosSemidef := by
  classical
  let F : T → Sq I := fun i => if (E i * Z).trace = 0 then 0 else E i
  have hf (i : T) : (F i).PosSemidef ∧ (E i - F i).PosSemidef := by
    unfold F
    split
    · rw [sub_zero]
      exact ⟨PosSemidef.zero,hp i⟩
    · rw [sub_self]
      exact ⟨hp i,PosSemidef.zero⟩
  have hd : 1 - (∑ i, F i) = ∑ i, (E i - F i) := by rw [sum_sub_distrib,hs]
  have hm : BinaryEffect (∑ i, F i) :=
    ⟨Matrix.posSemidef_sum _ (fun i _ => (hf i).1), hd.symm ▸
      Matrix.posSemidef_sum _ (fun i _ => (hf i).2)⟩
  refine ⟨_,hm.compl,?_,?_⟩
  · rw [hd, Matrix.sum_mul, trace_sum]
    refine sum_eq_zero fun i _ => ?_
    unfold F
    split
    · rename_i h
      rw [sub_zero,h]
    · rw [sub_self,Matrix.zero_mul,trace_zero]
  · rw [sub_sub_cancel, ← h₀, Matrix.sum_mul, trace_sum, sum_smul, ← sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    unfold F
    split
    · rw [Matrix.zero_mul,trace_zero,zero_smul,sub_zero]
      exact (hr i).1.smul (positive_trace_product (hp i) hx.1).1
    · rename_i h
      have he := binStart_pure_ensemble hu (fun j => (positive_trace_product (hp j) hz.1).1)
        hr h₁ h
      rw [he,sub_self]
      exact PosSemidef.zero

theorem binStart_reduce {X Z : Sq I} {Y : Sq G} {u : G → ℂ}
    (hx : IsQuantumState X) (hz : IsQuantumState Z) (hu : star u ⬝ᵥ u = 1)
    (w : Fin 2 → T → ℂ)
    (h₁ : Exact ![X,Z] (fun i => diagonal (w i)))
    (h₂ : Exact (fun i => diagonal (w i)) ![Y,vecProj u]) :
    ∃ D : Sq I, BinaryEffect D ∧ (D * Z).trace = 0 ∧
      (Y - ((1-D) * X).trace • vecProj u).PosSemidef := by
  obtain ⟨Φ,hΦ⟩ := h₁
  obtain ⟨E,hp,hs,he⟩ := QuantumErasure.effects_of_channel Φ
  obtain ⟨R,hr,hR⟩ := (diagonal_exact_iff _ _).mp h₂
  have hw (i : Fin 2) (j : T) : (E j * ![X,Z] i).trace = w i j := by
    rw [he,hΦ i]
    exact diagonal_apply_eq _ _
  apply binStart_group hx hz hu E hp hs R hr
  · change ∑ i, (E i * ![X,Z] 0).trace • R i = Y
    simp only [hw]
    exact hR 0
  · change ∑ i, (E i * ![X,Z] 1).trace • R i = vecProj u
    simp only [hw]
    exact hR 1

theorem binStart_classical_bound {X Z : Sq I} (N p : ℕ)
    (hx : IsQuantumState X) (hz : IsQuantumState Z) (w : Fin 2 → T → ℂ)
    (h₁ : Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)))
    (h₂ : Exact (fun i => diagonal (w i)) ![realDiag (binAux N),vecProj (binAnchor N)]) :
    binMiss X Z ^ p ≤ 1 / (binNorm N * (3/2)^N) := by
  have hs : (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) =
      ![tensorPowerMat X p,tensorPowerMat Z p] := by funext i; fin_cases i <;> rfl
  rw [hs] at h₁
  have htx := tensorPowerMat_isQuantumState hx p
  obtain ⟨D,hd,he,h⟩ := binStart_reduce htx (tensorPowerMat_isQuantumState hz p)
    (binAnchor_unit N) w h₁ h₂
  rw [hd.compl.trace_real htx] at h
  exact (binMiss_optimal p hx hz hd he).trans ((binStart_iff N _).mp h)

/-- Any finite classical alphabet can be replaced by two symbols without
    additional inputs when the second target is the specified pure state. -/
theorem binStart_classical_iff {X Z : Sq I} (N p : ℕ)
    (hx : IsQuantumState X) (hz : IsQuantumState Z) :
    (∃ m : ℕ, ∃ w : Fin 2 → Fin m → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) ![realDiag (binAux N),vecProj (binAnchor N)]) ↔
    binMiss X Z ^ p ≤ 1 / (binNorm N * (3/2)^N) := by
  constructor
  · rintro ⟨m,w,h₁,h₂⟩
    exact binStart_classical_bound N p hx hz w h₁ h₂
  · intro h
    obtain ⟨he,hz',ht,hq,hu⟩ := binMiss_data (Z := Z) hx
    exact ⟨2,(fun i j => (flagLaw (1 - binMiss X Z ^ p) i j : ℂ)),
      binFlag_supply p hx hz he hz' ht hq hu,
      (binStart_flag_iff N (pow_nonneg hq p) (pow_le_one₀ hq hu)).mpr h⟩

end QuantumCommon
