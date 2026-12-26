import QuantumCommon.AtForward
import QuantumCommon.AtAngleOrder

/-! Multiplicities for the two physical rows. The ranges of the tags
    need not be chosen as coordinate spaces. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2000000
variable {I D : Type} [Fintype I]

def atForwardOps (Q E : D → Sq I) (c : D → ℝ) : Fin 2 → D → Sq I :=
  ![E, fun g => atAngleU (E g) (Q g) (c g)]

theorem atForward_massCap [DecidableEq I] {W Z : Sq I}
    (hz : IsQuantumState Z) (hi : (Wᴴ*W)*(Wᴴ*W) = Wᴴ*W) :
    (W*Z*Wᴴ).trace.re ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(Complex.nonneg_iff.mp (hz.1.mul_mul_conjTranspose_same W).trace_nonneg).1, ?_⟩
  have hq : (1-Wᴴ*W)ᴴ * (1-Wᴴ*W) = 1-Wᴴ*W := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  have ht := (hz.1.mul_mul_conjTranspose_same (1-Wᴴ*W)).trace_nonneg
  rw [trace_mul_cycle, hq, Matrix.sub_mul, Matrix.one_mul, trace_sub, hz.2, sub_nonneg] at ht
  rw [trace_mul_cycle]
  exact (Complex.le_def.mp ht).1

variable {P : Fin 2 → D → Sq I} {E : D → Sq I} {c : D → ℝ}
  {Z s : Fin 2 → Sq I} {v : Fin 2 → D → ℝ}

theorem atForward_cross (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g)) (g : D) :
    (atForwardOps (P 1) E c 0 g)ᴴ * atForwardOps (P 1) E c 1 g =
      atAngleU (E g) (P 1 g) (c g) := by
  change (E g)ᴴ * _ = _
  rw [(ha g).eH.eq]
  exact (ha g).EU

theorem atForward_threshold (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g))
    (hP : ∀ i g, P i g ≤ s i) (i : Fin 2) (g : D) :
    (atForwardOps (P 1) E c i g)ᴴ * atForwardOps (P 1) E c i g ≤ s i := by
  fin_cases i
  · change (E g)ᴴ * E g ≤ s 0
    rw [(ha g).eH.eq,(ha g).e2]
    exact (ha g).Ele.trans (hP 0 g)
  · exact (ha g).Fle.trans (hP 1 g)

theorem atForward_effect (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g))
    (i : Fin 2) (g : D) :
    let W := atForwardOps (P 1) E c i g
    (Wᴴ*W)*(Wᴴ*W) = Wᴴ*W := by
  fin_cases i
  · change ((E g)ᴴ * E g) * ((E g)ᴴ * E g) = (E g)ᴴ * E g
    rw [(ha g).eH.eq,(ha g).e2,(ha g).e2]
  · exact (ha g).F2

theorem atForward_read (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g))
    (hv : ∀ i g, P i g * Z i = (v i g:ℂ) • P i g) (i : Fin 2) (g : D) :
    let W := atForwardOps (P 1) E c i g
    W * Z i * Wᴴ = (v i g:ℂ) • E g := by
  intro W
  have hw : W * P i g = W := by
    unfold W
    fin_cases i
    · exact (ha g).EP
    · exact (ha g).UQ
  have he : W * Wᴴ = E g := by
    unfold W
    fin_cases i
    · change E g * (E g)ᴴ = E g
      rw [(ha g).eH.eq,(ha g).e2]
    · exact (ha g).UU
  have hz : W * Z i = (v i g:ℂ) • W := by
    calc
      _ = W * (P i g * Z i) := by rw [← Matrix.mul_assoc,hw]
      _ = _ := by rw [hv, Matrix.mul_smul,hw]
  rw [hz, Matrix.smul_mul,he]

theorem atForward_trace (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g))
    (hv : ∀ i g, P i g * Z i = (v i g:ℂ) • P i g) (i : Fin 2) (g : D) :
    let W := atForwardOps (P 1) E c i g
    (W * Z i * Wᴴ).trace = (((E g).trace.re * v i g:ℝ):ℂ) := by
  dsimp only
  rw [atForward_read ha hv i g, trace_smul, smul_eq_mul, mul_comm, (ha g).Etrace,
    Complex.ofReal_mul, Complex.ofReal_re]

theorem atForward_mass [DecidableEq I] (hZ : ∀ i, IsQuantumState (Z i))
    (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g))
    (hv : ∀ i g, P i g * Z i = (v i g:ℂ) • P i g) (i : Fin 2) (g : D) :
    (E g).trace.re * v i g ∈ Set.Icc (0:ℝ) 1 := by
  have hh := atForward_massCap (hZ i) (atForward_effect ha i g)
  rwa [atForward_trace ha hv i g, Complex.ofReal_re] at hh

end QuantumCommon
