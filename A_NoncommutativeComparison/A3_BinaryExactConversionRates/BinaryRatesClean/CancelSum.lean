import PositiveTest

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {s : ℝ} {X : Sq D} {Y : Sq O} {W : Sq F}
    {Φ : CPTPMap (D ⊕ F) (O ⊕ F)} {Ψ : CPTPMap D O}

theorem test_iff (hu : s < 1) :
    Full Ψ X Y s 0 ↔ ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)),
      T.PosSemidef → Signed s (statistic s Y ((amp I Ψ).apply T)) (statistic s X T) := by
  have e (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)) (ht : T.PosSemidef) :=
    signed_gauge_iff (((amp I Ψ).apply_posSemidef ht).mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ Y))
      (ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ X)) hu
  constructor
  · intro h I _ _ T ht
    apply (e I T ht).mp
    simpa only [mul_zero,exp_zero,one_mul] using h I T ht
  · intro h I _ _ T ht
    rw [mul_zero,exp_zero,one_mul]
    exact (e I T ht).mpr (h I T ht)

theorem full_of_solution {R : CPMap D F} (sol : Solves Φ R)
    (out : ∀ T, Ψ.apply T = (splitL Φ).apply T + (splitU Φ).apply (R.apply T))
    (h : Full Φ (fromBlocks X 0 0 W) (fromBlocks Y 0 0 W) s 0)
    (hu : s < 1) : Full Ψ X Y s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ T ht
  have p := pair_test h hu ht ((liftCP I R).apply_posSemidef ht)
  have fix := liftCP_add_comp I (C:=R) (L:=splitR Φ) (U:=splitV Φ) (R:=R) sol T
  rw [← fix,← amp_add_comp I out T] at p
  exact ⟨fun hs => le_of_add_le_add_right (p.1 hs),
    fun hs => le_of_add_le_add_right (p.2 hs)⟩

theorem cancel_uniform (h : Full Φ (fromBlocks X 0 0 W) (fromBlocks Y 0 0 W) s 0)
    (hs : 0 < s) (hu : s < 1) (hw : IsUnit W) :
    ∃ Ψ : CPTPMap D O, ∀ (A : Sq D) (B : Sq O) (C : Sq F) (t : ℝ), t < 1 →
      Full Φ (fromBlocks A 0 0 C) (fromBlocks B 0 0 C) t 0 → Full Ψ A B t 0 := by
  obtain ⟨R,sol⟩ := positive_test h hs hu hw
  obtain ⟨Ψ,out⟩ := channel_of_map Φ sol
  exact ⟨Ψ,fun _ _ _ _ ht p => full_of_solution sol out p ht⟩

theorem cancel_sum {J : Type*} {x : J → Sq D} {y : J → Sq O} {w : J → Sq F}
    {t : J → ℝ} (hu : ∀ j, t j < 1) (pos : ∃ j, 0 < t j ∧ IsUnit (w j))
    (h : ∀ j, Full Φ (fromBlocks (x j) 0 0 (w j)) (fromBlocks (y j) 0 0 (w j)) (t j) 0) :
    ∃ Ψ : CPTPMap D O, ∀ j, Full Ψ (x j) (y j) (t j) 0 := by
  obtain ⟨j,hj,hw⟩ := pos
  obtain ⟨Ψ,k⟩ := cancel_uniform (h j) hj (hu j) hw
  exact ⟨Ψ,fun i => k _ _ _ _ (hu i) (h i)⟩

end JointLift
#print axioms JointLift.test_iff
#print axioms JointLift.full_of_solution
#print axioms JointLift.cancel_uniform
#print axioms JointLift.cancel_sum
