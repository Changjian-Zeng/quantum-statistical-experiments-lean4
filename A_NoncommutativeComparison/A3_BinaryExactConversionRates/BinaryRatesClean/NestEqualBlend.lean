import NestEqualInterior

noncomputable section
namespace NestEqual
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I]
    {B A : Sq I} {a δ : ℝ}

theorem adjust (hb : IsQuantumState B) (ha : IsQuantumState A) (op : ∀ᶠ T in 𝓝 A, T.IsHermitian → T.PosDef)
    (au : a < 1/2) (dl : 0 < δ) (du : δ ≤ 1)
    (Φ Ψ : CPTPMap I I)
    (b : (1-δ) • current Φ Ψ a B + δ • A = B)
    (e : (1-δ) • (a • Φ.apply A + (1-a) • Ψ.apply A) + δ • A = A) :
    ∀ᶠ X in 𝓝 B, IsQuantumState X →
      ∃ U V : CPTPMap I I,
        current U V a X = B ∧
        a • U.apply A + (1-a) • V.apply A = A := by
  let c := (1-δ)/(δ*(1-2*a))
  have r : δ*(1-2*a)*c = 1-δ :=
    mul_div_cancel₀ _ (mul_pos dl (by linarith : 0 < 1-2*a)).ne'
  filter_upwards [interior op hb ha Φ Ψ a ((1-a)*c),interior op hb ha Φ Ψ a (-a*c)]
    with X u v h
  obtain ⟨U,j⟩ := blend_constant Φ (u h) dl du
  obtain ⟨V,k⟩ := blend_constant Ψ (v h) dl du
  refine ⟨U,V,?_,?_⟩
  · change (1-a) • U.apply X + a • V.apply X = B
    rw [j X h,k X h]
    have t := congrArg (fun z => z • (current Φ Ψ a B - current Φ Ψ a X)) r
    calc
      _ = (1-δ) • current Φ Ψ a X + δ • A +
          (δ*(1-2*a)*c) • (current Φ Ψ a B - current Φ Ψ a X) := by
            unfold current
            module
      _ = B := by
        rw [t,smul_sub]
        exact Eq.trans (by abel) b
  · rw [j A ha,k A ha]
    exact Eq.trans (by module) e

end NestEqual
#print axioms NestEqual.adjust
