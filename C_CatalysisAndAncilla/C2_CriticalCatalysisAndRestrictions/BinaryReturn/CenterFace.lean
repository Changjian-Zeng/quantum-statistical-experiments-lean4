import CenterNorm

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}

open FlagMixture FlagCompletion
variable {L R : Matrix O O ℂ} {t d p q c : ℝ} {D : Type} [Fintype D] [DecidableEq D]

def InFace (V L : Matrix O O ℂ) : Prop := ∀ A : Matrix O O ℂ, A * V = 0 → A * L = 0

omit [DecidableEq D] in
theorem lift_face {W : Matrix O D ℂ} (w : rest W * V = 0)
    (a : L.IsHermitian) (b : InFace V L) : W * (Wᴴ * L * W) * Wᴴ = L := by
  have u := b _ w
  rw [rest,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at u
  have z := congrArg Matrix.conjTranspose u
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,a.eq] at z
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc W Wᴴ L,← u,Matrix.mul_assoc,← z]

theorem lift_correction {W : Matrix O D ℂ} (w : rest W * V = 0)
    (a : L.IsHermitian) (b : InFace V L) (i : R.IsHermitian) (j : InFace V R)
    (hv : V.IsHermitian)
    (k : Correctable p q d (Wᴴ * V * W) (Wᴴ * L * W) (Wᴴ * R * W)) :
    Correctable p q d V L R := by
  have u := lift_face w a b
  have v := lift_face w i j
  have z := lift_face w hv (show InFace V V from fun _ e => e)
  have e := (k.1.posSemidef.mul_mul_conjTranspose_same W).nonneg
  have g := (k.2.posSemidef.mul_mul_conjTranspose_same W).nonneg
  simp only [increase,decrease,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,u,v,z] at e g
  exact ⟨e,g⟩

theorem face_near_ne (p q : ℝ) (hd : 0 < d) (hv : V.PosSemidef) (tv : V.trace ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L R : Matrix O O ℂ,
      L.IsHermitian → R.IsHermitian → InFace V L → InFace V R →
      ‖L‖ < δ → ‖R‖ < δ → Correctable p q d V L R := by
  obtain ⟨S,W,m,_,hm,_,z,w⟩ := spectral_range hv tv
  obtain ⟨ε,hε,b⟩ := interior_near p q hd hm z
  have a : Continuous (fun M : Matrix O O ℂ => ‖Wᴴ * M * W‖) := by fun_prop
  have x : ‖Wᴴ * (0 : Matrix O O ℂ) * W‖ < ε := by simpa using hε
  obtain ⟨δ,k,l⟩ := Metric.eventually_nhds_iff.mp
    (a.continuousAt.eventually (gt_mem_nhds x))
  refine ⟨δ,k,?_⟩
  intro L R u v i j f g
  exact lift_correction w u i v j hv.isHermitian
    (b _ _ (isHermitian_conjTranspose_mul_mul W u)
      (isHermitian_conjTranspose_mul_mul W v) (l (by simpa using f)) (l (by simpa using g)))

theorem face_near (p q : ℝ) (hd : 0 < d) (hv : V.PosSemidef) (tv : V.trace = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L R : Matrix O O ℂ,
      L.IsHermitian → R.IsHermitian → InFace V L → InFace V R →
      ‖L‖ < δ → ‖R‖ < δ → Correctable p q d V L R :=
  face_near_ne p q hd hv (by rw [tv]; exact one_ne_zero)

end FlagSplice
