import ActualMoments
import FormConclusion
import ComplexSpan
import OrbitTwirl

noncomputable section
namespace PeakForms
open Matrix QCert JointGrid CongruentForms TraceStates
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {L : Type} {X A B : Packet L} {n : ℕ}
    {U : Matrix (Fin n → X.D) A.D ℂ} {V : Matrix (Fin n → X.D) B.D ℂ}

theorem simple_scalar (a : Simple A) {H : Sq A.D} (h : Links A A H) :
    ∃ z : ℂ, H = z • (1 : Sq A.D) := by
  refine link_span h (fun M => ∃ z : ℂ, M = z • (1 : Sq A.D)) ?_ ?_ ?_ ?_
  · exact ⟨0,(zero_smul _ _).symm⟩
  · rintro M N ⟨z,rfl⟩ ⟨w,rfl⟩
    exact ⟨z+w,(add_smul _ _ _).symm⟩
  · rintro z M ⟨w,rfl⟩
    exact ⟨z*w,smul_smul _ _ _⟩
  · exact fun M hm _ hl => a M hm hl

theorem orbit_links (X : Packet L) (σ : Equiv.Perm (Fin n)) :
    Links (X.tensor n) (X.tensor n) (orbitPerm X.D σ) :=
  fun i => orbitPerm_tensor (X.val i) σ

theorem orbit_corner (u : Links (X.tensor n) A U) (v : Links (X.tensor n) B V)
    (σ : Equiv.Perm (Fin n)) :
    Links B A (Vᴴ * orbitPerm X.D σ * U) :=
  (v.star.comp (orbit_links X σ)).comp u

theorem twirl_corner {D E F : Type} [Fintype D] [DecidableEq D] [Fintype E]
    (U : Matrix (Fin n → D) E ℂ) (V : Matrix (Fin n → D) F ℂ) (H : Sq E) :
    Vᴴ * twirl (U * H * Uᴴ) * V =
      ∑ σ : Equiv.Perm (Fin n),
        (Vᴴ * orbitPerm D σ * U) * H * (Vᴴ * orbitPerm D σ * U)ᴴ := by
  rw [twirl_eq,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem twirl_zero (u : Links (X.tensor n) A U) (v : Links (X.tensor n) B V)
    (dis : ∀ T, Links B A T → T = 0) (H : Sq A.D) :
    Vᴴ * twirl (U * H * Uᴴ) * V = 0 := by
  rw [twirl_corner]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [dis _ (orbit_corner u v σ),Matrix.zero_mul,Matrix.zero_mul]

theorem orbit_scalar (a : Simple A) (hu : Uᴴ * U = 1) (u : Links (X.tensor n) A U)
    (σ : Equiv.Perm (Fin n)) :
    ∃ z : ℂ, Uᴴ * orbitPerm X.D σ * U = z • (1 : Sq A.D) ∧ (σ = 1 → z = 1) := by
  by_cases h : σ = 1
  · subst σ
    exact ⟨1,by rw [orbitPerm_one,Matrix.mul_one,hu,one_smul],fun _ => rfl⟩
  obtain ⟨z,e⟩ := simple_scalar a (orbit_corner u u σ)
  exact ⟨z,e,fun eq => (h eq).elim⟩

theorem twirl_self (a : Simple A) (hu : Uᴴ * U = 1) (u : Links (X.tensor n) A U) :
    ∃ t : ℝ, 0 < t ∧ ∀ H : Sq A.D, Uᴴ * twirl (U * H * Uᴴ) * U = (t:ℂ) • H := by
  choose z e h using orbit_scalar a hu u
  refine ⟨∑ σ, Complex.normSq (z σ),?_,fun H => ?_⟩
  · refine Finset.sum_pos' (fun σ _ => Complex.normSq_nonneg _) ⟨1,Finset.mem_univ _,?_⟩
    rw [h 1 rfl,map_one]
    exact one_pos
  rw [twirl_corner,Complex.ofReal_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [e σ,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,Complex.star_def,Complex.mul_conj]

end PeakForms
#print axioms PeakForms.simple_scalar
#print axioms PeakForms.orbit_links
#print axioms PeakForms.orbit_corner
#print axioms PeakForms.twirl_corner
#print axioms PeakForms.twirl_zero
#print axioms PeakForms.orbit_scalar
#print axioms PeakForms.twirl_self