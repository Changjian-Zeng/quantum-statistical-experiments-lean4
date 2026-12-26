import Mathlib
import QuantumCommon.Choi
import QuantumCommon.SpanConst

noncomputable section
namespace NestEqual
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]
    {B A H K : Sq D} {a δ : ℝ} {m : ℕ}

def splitWord (D : Type) (m : ℕ) : (Fin (m+1) → D) ≃ (D × (Fin m → D)) :=
  (Fin.consEquiv (n:=m) (fun _ => D)).symm

def front (B : Sq D) (T : Sq (Fin m → D)) : Sq (Fin (m+1) → D) :=
  (B ⊗ₖ T).submatrix (splitWord D m) (splitWord D m)

omit [Fintype D] [DecidableEq D] in
theorem front_tensor (B : Sq D) (m : ℕ) :
    front B (tensorPowerMat B m) = tensorPowerMat B (m+1) := by
  ext i j : 1
  rw [tensorPowerMat_apply,Fin.prod_univ_succ]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem front_add (B A : Sq D) (T : Sq (Fin m → D)) :
    front (B+A) T = front B T + front A T := by
  unfold front
  rw [add_kronecker]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem front_scale (a : ℝ) (B : Sq D) (T : Sq (Fin m → D)) :
    front (a • B) T = a • front B T := by
  unfold front
  rw [smul_kronecker]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem front_right_add (B : Sq D) (S T : Sq (Fin m → D)) :
    front B (S+T) = front B S + front B T := by
  unfold front
  rw [kronecker_add]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem front_right_scale (a : ℝ) (B : Sq D) (T : Sq (Fin m → D)) :
    front B (a • T) = a • front B T := by
  unfold front
  rw [kronecker_smul]
  rfl

theorem front_channel (hh : IsQuantumState H) (Φ : CPTPMap (Fin m → D) (Fin m → D)) :
    ∃ Γ : CPTPMap (Fin (m+1) → D) (Fin (m+1) → D),
    ∀ B : Sq D, IsQuantumState B →
      Γ.apply (tensorPowerMat B (m+1)) = front H (Φ.apply (tensorPowerMat B m)) := by
  obtain ⟨U,u⟩ := constant_state_channel D _ hh
  refine ⟨relabel (splitWord D m) (splitWord D m) (kronChannel U Φ),fun B p => ?_⟩
  rw [← front_tensor,front,relabel_apply,kron_apply,u,p.2,one_smul]
  rfl

theorem convex_channel (Φ Ψ : CPTPMap D D) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x+y=1) :
    ∃ Γ : CPTPMap D D, ∀ M, Γ.apply M = x • Φ.apply M + y • Ψ.apply M := by
  let L : Sq D →ₗ[ℂ] Sq D := x • Φ.toLinearMap + y • Ψ.toLinearMap
  apply (channel_iff_kraus L).mp
  apply (channel_iff_choi L).mpr
  constructor
  · intro M
    change (x • Φ.apply M + y • Ψ.apply M).trace = M.trace
    rw [trace_add,trace_smul,trace_smul,Φ.apply_trace,Ψ.apply_trace,← add_smul,e,one_smul]
  · exact ((channel_choi_psd _ (QuantumCommon.kraus_channel Φ)).smul hx).add
      ((channel_choi_psd _ (QuantumCommon.kraus_channel Ψ)).smul hy)

theorem step_channel (ha : IsQuantumState A) (hh : IsQuantumState H)
    (dl : 0 < δ) (du : δ < 1) (Φ : CPTPMap (Fin m → D) (Fin m → D)) :
    ∃ Γ : CPTPMap (Fin (m+1) → D) (Fin (m+1) → D),
    ∀ B : Sq D, IsQuantumState B →
      (1-δ^(m+1)) • Γ.apply (tensorPowerMat B (m+1)) =
        (1-δ) • front H (tensorPowerMat B m) +
          δ • front A ((1-δ^m) • Φ.apply (tensorPowerMat B m)) := by
  obtain ⟨U,u⟩ := front_channel hh (CPTPMap.id (Fin m → D))
  obtain ⟨V,v⟩ := front_channel ha Φ
  have p := sub_pos.mpr du
  have q : 0 ≤ 1-δ^m := sub_nonneg.mpr (pow_le_one₀ dl.le du.le)
  have g : 0 < 1-δ^(m+1) := sub_pos.mpr (pow_lt_one₀ dl.le du (Nat.succ_ne_zero m))
  have e : (1-δ)/(1-δ^(m+1)) + (δ*(1-δ^m))/(1-δ^(m+1)) = 1 := by
    rw [← add_div,div_eq_iff g.ne',pow_succ]
    ring
  obtain ⟨Γ,r⟩ := convex_channel U V (by positivity) (by positivity) e
  refine ⟨Γ,fun B b => ?_⟩
  rw [r,u B b,v B b,CPTPMap.id_apply,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ g.ne',
    mul_div_cancel₀ _ g.ne',front_right_scale,smul_smul]

end NestEqual
#print axioms NestEqual.splitWord
#print axioms NestEqual.front
#print axioms NestEqual.front_tensor
#print axioms NestEqual.front_add
#print axioms NestEqual.front_scale
#print axioms NestEqual.front_right_add
#print axioms NestEqual.front_right_scale
#print axioms NestEqual.front_channel
#print axioms NestEqual.step_channel
