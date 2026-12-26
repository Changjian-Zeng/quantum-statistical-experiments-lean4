import QuantumCommon.ArcCurve
import QuantumCommon.ArcAxis

/-! Realize the circular two-step chain in both orientations. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

variable {V : Fin 3 → Sq ι} {f : ℝ × ℝ → Sq ι}

def arcList (t : ℝ) (z : ℂ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (hz : ‖z‖ = 1) :
    List (Fin 3 × Set.Icc (0:ℝ) 1) :=
  [(2,⟨(arcShift t z).2,(arcShift_mem ht hz).2⟩),
    (1,⟨(arcShift t z).1,(arcShift_mem ht hz).1⟩)]

def ArcChain (V : Fin 3 → Sq ι) (S : Sq ι) (g : ℝ → ℂ → Sq ι) : Prop :=
  ∀ t z (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (hz : ‖z‖ = 1),
    IndexPath V 0 (arcList t z ht hz) (Sᴴ * g t z * S)

theorem arcRelative_restore (hr : R.PosDef) (A : Sq ι) :
    mpow R (1/2) * indexRelative R A * (mpow R (1/2))ᴴ = A := by
  obtain ⟨_,g,h,_⟩ := mean_sqrt_products hr
  rw [(mpow_posDef hr (1/2)).1.eq,indexRelative,← Matrix.mul_assoc,← Matrix.mul_assoc,
    g,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]

theorem arcChain (hr : (V 0).PosDef) (ha : (V 1).PosDef)
    (hm : ∀ x : ℝ × ℝ, HasMean (mpow (indexRelative (V 0) (V 1)) x.1)
      (indexRelative (V 0) (V 2)) x.2 (f x)) :
    ArcChain V (mpow (V 0) (1/2)) (fun t z => f (arcShift t z)) := by
  intro t z ht hz
  let S := mpow (V 0) (1/2)
  have hS := mpow_posDef hr (1/2)
  have hh : S * Sᴴ = V 0 := by rw [hS.1.eq]; exact (mean_sqrt_products hr).1
  have h₁ := hasMean_congr
    (hasMean_from_one (indexRelative_pos hr ha) (arcShift t z).1) hS.isUnit
  have h₂ := hasMean_congr (hm (arcShift t z)) hS.isUnit
  rw [Matrix.mul_one,hh,arcRelative_restore hr] at h₁
  rw [arcRelative_restore hr] at h₂
  simp only [arcList,IndexPath]
  refine ⟨_,⟨_,rfl,h₁⟩,?_⟩
  rw [hS.1.eq] at h₂ ⊢
  exact h₂

theorem arcChain_flip {S : Sq ι} {g : ℝ → ℂ → Sq ι} (hS : S.IsHermitian) (h : ArcChain V S g) :
    ArcChain (fun i => (V i)ᵀ) Sᵀ (fun t z => (g t z)ᵀ) := by
  intro t z ht hz
  have v := indexPath_transpose (h t z ht hz)
  rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc,
    ← conjTranspose_transpose_eq_transpose_conjTranspose] at v
  have he : Sᵀᴴ = Sᵀ := by rw [conjTranspose_transpose_eq_transpose_conjTranspose,hS.eq]
  rw [he] at v ⊢
  exact v

theorem arcNotScalar (hr : R.PosDef)
    (hne : (R*A*B).trace ≠ (R*B*A).trace) :
    ¬ ∃ b : ℝ, indexRelative R B = (b:ℂ) • (1 : Sq ι) := by
  rintro ⟨b,h⟩
  have hb := arcRelative_restore hr B
  rw [h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,(mpow_posDef hr (1/2)).1.eq,
    (mean_sqrt_products hr).1] at hb
  apply hne
  rw [← hb,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,trace_smul,trace_smul,
    trace_mul_cycle]

end QuantumCommon
