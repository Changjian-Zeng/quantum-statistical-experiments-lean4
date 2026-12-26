import NestEqualStep

noncomputable section
namespace NestEqual
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]
    {B A H K : Sq D} {a δ : ℝ} {m : ℕ}

def ExactBlend (B A : Sq D) (a b δ : ℝ) (m : ℕ)
    (Φ Ψ : CPTPMap (Fin m → D) (Fin m → D)) : Prop :=
  (1-δ^m) • (a • Φ.apply (tensorPowerMat B m) + b • Ψ.apply (tensorPowerMat B m)) +
    δ^m • tensorPowerMat A m = tensorPowerMat B m

theorem chain_step {x y : ℝ}
    (b : (1-δ) • (x • H + y • K) + δ • A = B)
    {Φ Ψ : CPTPMap (Fin m → D) (Fin m → D)}
    {U V : CPTPMap (Fin (m+1) → D) (Fin (m+1) → D)}
    (z : ExactBlend B A x y δ m Φ Ψ)
    (u : (1-δ^(m+1)) • U.apply (tensorPowerMat B (m+1)) =
        (1-δ) • front H (tensorPowerMat B m) +
          δ • front A ((1-δ^m) • Φ.apply (tensorPowerMat B m)))
    (v : (1-δ^(m+1)) • V.apply (tensorPowerMat B (m+1)) =
        (1-δ) • front K (tensorPowerMat B m) +
          δ • front A ((1-δ^m) • Ψ.apply (tensorPowerMat B m))) :
    ExactBlend B A x y δ (m+1) U V := by
  have e := congrArg (fun T => δ • front A T) z
  have f := congrArg (fun X => front X (tensorPowerMat B m)) b
  simp only [front_scale,front_add,front_tensor] at f
  unfold ExactBlend at *
  rw [smul_add,smul_comm (1-δ^(m+1)) x,smul_comm (1-δ^(m+1)) y,u,v]
  simp only [front_right_add,front_right_scale,front_tensor,smul_add] at e ⊢
  rw [← f,← e]
  rw [pow_succ]
  module

theorem chain (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hh : IsQuantumState H) (hk : IsQuantumState K)
    (dl : 0 < δ) (du : δ < 1)
    (b : (1-δ) • ((1-a) • H + a • K) + δ • A = B)
    (e : (1-δ) • (a • H + (1-a) • K) + δ • A = A) (m : ℕ) :
    ∃ Φ Ψ : CPTPMap (Fin m → D) (Fin m → D),
      ExactBlend B A (1-a) a δ m Φ Ψ ∧ ExactBlend A A a (1-a) δ m Φ Ψ := by
  induction m with
  | zero =>
    refine ⟨CPTPMap.id _, CPTPMap.id _,?_⟩
    have c : tensorPowerMat A 0 = tensorPowerMat B 0 := by
      ext i j : 1
      simp [tensorPowerMat_apply]
    simp [ExactBlend,c]
  | succ m ih =>
    obtain ⟨Φ,Ψ,p,q⟩ := ih
    obtain ⟨U,u⟩ := step_channel ha hh dl du Φ
    obtain ⟨V,v⟩ := step_channel ha hk dl du Ψ
    exact ⟨U,V,chain_step b p (u B hb) (v B hb),chain_step e q (u A ha) (v A ha)⟩

end NestEqual
#print axioms NestEqual.ExactBlend
#print axioms NestEqual.chain_step
#print axioms NestEqual.chain
