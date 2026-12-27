import NcFloorDrop

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    {m : ℕ} {T B : Super m D R Unit} {p d : ℝ}

scoped notation "FloorChoiMap" => (fun (m : ℕ) (D R : Type) =>
  (LinearMap.mk (AddHom.mk (fun T : Super m D R Unit => FloorChoi T) (fun _ _ => rfl))
    (fun _ _ => rfl) : Super m D R Unit →ₗ[ℂ] Sq (FloorIndex m D R)))

omit [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] in
theorem floor_choi_scale (p : ℝ) (T : Super m D R Unit) :
    FloorChoi (p • T) = p • FloorChoi T := rfl

theorem floor_choi_le :
    p • FloorChoi B ≤ FloorChoi T ↔
    p • choiOnPairs (ActionMap B) ≤ choiOnPairs (ActionMap T) := by
  rw [floor_action_shuffle,floor_action_shuffle]
  let e := floorPair m D R
  change (p • choiOnPairs (ActionMap B)).submatrix e e ≤
    (choiOnPairs (ActionMap T)).submatrix e e ↔ _
  exact ⟨fun h => floor_submatrix_mono h e.symm,fun h => floor_submatrix_mono h e⟩

theorem floor_choi_adj :
    (FloorChoi T).IsHermitian ↔ (choiOnPairs (ActionMap T)).IsHermitian := by
  rw [floor_action_shuffle]
  let e := floorPair m D R
  exact ⟨fun h => h.submatrix e.symm,fun h => h.submatrix e⟩

theorem floor_lower {C E : Sq (FloorIndex m D R)}
    (ha : C*Cᴴ = FloorChoi B) (he : FloorChoi T = d • FloorChoi B - C*E*Cᴴ)
    (ht : (choiOnPairs (ActionMap T)).IsHermitian) (hn : ‖E‖ ≤ d-p) :
    p • choiOnPairs (ActionMap B) ≤ choiOnPairs (ActionMap T) :=
  floor_choi_le.mp (floor_matrix_drop ha he (floor_choi_adj.mpr ht) hn)

theorem floor_cp_from_lower (hb : (FloorChoi B).PosSemidef) (hp : 0 ≤ p)
    (ht : p • choiOnPairs (ActionMap B) ≤ choiOnPairs (ActionMap T))
    (htr : ∀ X, (ActionMap T X).trace = X.trace) : QCert.channel (ActionMap T) := by
  apply (channel_iff_choi _).mpr
  exact ⟨htr,Matrix.nonneg_iff_posSemidef.mp
    ((((floor_action_pos B).mp hb).smul hp).nonneg.trans ht)⟩

theorem floor_residual_half (ht : (1/2:ℝ) • choiOnPairs (ActionMap B) ≤ choiOnPairs (ActionMap T))
    (hb : ∀ X, (ActionMap B X).trace = X.trace) (htr : ∀ X, (ActionMap T X).trace = X.trace) :
    ∃ L : CPTPMap (Space m D R) (Space m D Unit), ∀ X,
      ActionMap T X = (1/2:ℝ) • ActionMap B X + (1/2:ℝ) • L.apply X := by
  let F := (2:ℂ) • ActionMap T - ActionMap B
  have hf (X) : F X = (2:ℝ) • ActionMap T X - ActionMap B X := by
    simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,← Complex.coe_smul,Complex.ofReal_ofNat]
  have ht' : ∀ X, (F X).trace = X.trace := by
    intro X
    rw [hf,trace_sub,trace_smul,htr,hb,two_smul,add_sub_cancel_right]
  have hp : (choiOnPairs F).PosSemidef := by
    have he : choiOnPairs F = (2:ℝ) • choiOnPairs (ActionMap T) - choiOnPairs (ActionMap B) := by
      ext x y
      exact congrArg (fun A => A x.2 y.2) (hf (single x.1 y.1 1))
    have hh := smul_le_smul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)
    rw [smul_smul,mul_one_div_cancel (by norm_num : (2:ℝ) ≠ 0),one_smul] at hh
    rw [he]
    exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)
  obtain ⟨L,_,hl⟩ := kraus_of_choi_psd F ht' hp
  refine ⟨L,fun X => ?_⟩
  rw [hl,hf]
  module

end NoncommutingTargetRates
