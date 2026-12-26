import QuantumCommon.ArcCurve

/-! Conversion of the real quadratic polynomial to its circular harmonics. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

variable {E G S T U H C F J D : Sq ι} {f : ℝ → ℂ → Sq ι}

def arcModeSeries (t : ℝ) (z : ℂ) (H C F J D : Sq ι) :=
  indexDegree_series t (H + z • D + (z • D)ᴴ)
    (C + z • F + (z • F)ᴴ + z^2 • J + (z^2 • J)ᴴ)

def ArcError (f : ℝ → ℂ → Sq ι) (H C F J D : Sq ι) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun x : ℝ × ℂ => ((x.1:ℂ)^2)⁻¹ •
    (f x.1 x.2 - arcModeSeries x.1 x.2 H C F J D)) (arcNear z) (𝓝 0)

def arcTwo (x : ℝ × ℝ) (E G S T U : Sq ι) : Sq ι :=
  1 + (x.1:ℂ) • E + (x.2:ℂ) • G + (x.1:ℂ)^2 • S +
    ((x.1:ℂ)*(x.2:ℂ)) • T + (x.2:ℂ)^2 • U

omit [Fintype ι] in
theorem arcMode_rewrite (he : E.IsHermitian) (hg : G.IsHermitian)
    (hs : S.IsHermitian) (ht : T.IsHermitian) (hu : U.IsHermitian)
    (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    arcTwo (arcShift t z) E G S T U =
      arcModeSeries t z (E+G) ((3/2:ℂ) • (S+U) + T)
        (S - Complex.I • U + ((1-Complex.I)/2) • T)
        ((1/4:ℂ) • (S-Complex.I • T-U)) (indexDegree_mode E G) := by
  have g := indexDegree_quadratic_angle hs ht hu hz
  dsimp only at g
  rw [arcModeSeries,← indexDegree_linear_angle he hg,← g]
  simp only [arcShift,arcTwo,indexDegree_series,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,smul_add]
  module

theorem arcMode_peano {a : ℝ × ℝ → Sq ι}
    (he : E.IsHermitian) (hg : G.IsHermitian)
    (hs : S.IsHermitian) (ht : T.IsHermitian) (hu : U.IsHermitian)
    (hp : (fun x => a x - arcTwo x E G S T U) =o[𝓝 0] (fun x => ‖x‖^2)) :
    ∃ C F J : Sq ι, C.IsHermitian ∧
      ArcError (fun t z => a (arcShift t z)) (E+G) C F J (indexDegree_mode E G) := by
  refine ⟨(3/2:ℂ) • (S+U) + T,S - Complex.I • U + ((1-Complex.I)/2) • T,
    (1/4:ℂ) • (S-Complex.I • T-U),?_,?_⟩
  · simp [Matrix.IsHermitian,conjTranspose_smul,hs.eq,hu.eq,ht.eq]
  · intro z _
    refine (arcShift_peano hp z).congr' ?_
    filter_upwards [arcNear_unit z] with x hx
    simp only [arcMode_rewrite he hg hs ht hu x.1 hx]

omit [Fintype ι] in
theorem arcMode_transpose (t : ℝ) (z : ℂ) :
    (arcModeSeries t z H C F J D)ᵀ = arcModeSeries t z Hᵀ Cᵀ Fᵀ Jᵀ Dᵀ := by
  have e (s : ℂ) (A : Sq ι) : ((s • A)ᴴ)ᵀ = (s • Aᵀ)ᴴ := by ext i j; rfl
  simp only [arcModeSeries,indexDegree_series,transpose_add,transpose_smul,
    transpose_one,e]

omit [Fintype ι] in
theorem arcMode_flip (ha : ArcError f H C F J D) :
    ArcError (fun t z => (f t z)ᵀ) Hᵀ Cᵀ Fᵀ Jᵀ Dᵀ := by
  intro z hz
  have g : Continuous (fun A : Sq ι => Aᵀ) := by fun_prop
  have q := (g.tendsto 0).comp (ha z hz)
  simpa only [Function.comp_def,transpose_zero,transpose_smul,transpose_sub,
    arcMode_transpose] using q

end QuantumCommon
