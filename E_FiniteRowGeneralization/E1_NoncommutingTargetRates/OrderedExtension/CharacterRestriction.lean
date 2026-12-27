import CharacterExtension
import LiftReal
import PositiveCharacters.Forms

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {F : System T → ℝ}

open Real PositiveCharacters

def scalarRead (F : System T → ℝ) (x : T → ℝ) : ℝ :=
  if h : Strict x then F (state (ray x h)) else 0

theorem scalar_value (F : System T → ℝ) {x : T → ℝ} (h : Strict x) :
    scalarRead F x = F (state (ray x h)) := dite_eq_left h

theorem scalar_character (hp : ∀ A, 0 < F A) (hu : F 1 = 1)
    (hm : ∀ A B, F (A*B) = F A * F B) :
    Character (scalarRead F) := by
  refine ⟨fun x hx => ?_,?_,fun x hx y hy => ?_⟩
  · rw [scalar_value F hx]
    exact hp _
  · rw [scalar_value F strict_one,ray_one,hu]
  · rw [scalar_value F (strict_prod hx hy),scalar_value F hx,scalar_value F hy,← ray_mul x y hx hy,hm]

theorem scalar_degree (hm : ∀ A B, F (A*B) = F A * F B)
    (hw : ∀ p (hp : 0 < p), F (state (weight T p hp)) = p) :
    DegreeOne (scalarRead F) := by
  intro a ha x hx
  have h : Strict (fun _ : T => a) := fun _ => ha
  change scalarRead F ((fun _ : T => a) * x) = _
  rw [scalar_value F (strict_prod h hx),scalar_value F hx,← ray_mul _ _ h hx,hm]
  exact congrArg (· * F (state (ray x hx))) (hw a ha)

theorem ray_fold {x y : T → ℝ} (hx : Strict x) (hy : Strict y) :
    reaches (state (ray (x+y) (fun i => add_pos (hx i) (hy i))))
      (state (ray x hx) + state (ray y hy)) := by
  rw [← state_stack,reaches_state]
  refine ⟨JointLift.foldChannel Unit,fun i => ?_⟩
  change (JointLift.foldChannel Unit).apply
    (fromBlocks (x i • (1 : Sq Unit)) 0 0 (y i • (1 : Sq Unit))) = (x i + y i) • (1 : Sq Unit)
  rw [JointLift.fold_apply,add_smul]
  rfl

theorem scalar_super (hs : ∀ A B, F (A+B) = F A + F B)
    (h : ∀ A B, reaches A B → F B ≤ F A) :
    Super (scalarRead F) := by
  intro x hx y hy
  have p : Strict (x+y) := fun i => add_pos (hx i) (hy i)
  rw [scalar_value F hx,scalar_value F hy,scalar_value F p,← hs]
  exact h _ _ (ray_fold hx hy)

theorem scalar_sub (hs : ∀ A B, F (A+B) = F A + F B)
    (h : ∀ A B, reaches A B → F A ≤ F B) :
    PositiveCharacters.Sub (scalarRead F) := by
  intro x hx y hy
  have p : Strict (x+y) := fun i => add_pos (hx i) (hy i)
  rw [scalar_value F hx,scalar_value F hy,scalar_value F p,← hs]
  exact h _ _ (ray_fold hx hy)

variable [Fintype T] {w : T → ℝ}

theorem scalar_packet (hp : ∀ A, 0 < F A) (hm : ∀ A B, F (A*B) = F A * F B)
    (q : Formula (scalarRead F) w) :
    OrderFamily.Reading w (packetRead F) := by
  refine ⟨packet_nonneg hp,packet_pos hp,packet_mul hm,?_⟩
  intro x
  have hx : Strict (fun i => exp (x i)) := fun _ => exp_pos _
  have a := (q _ hx).2
  rw [scalar_value F hx] at a
  simp only [log_exp] at a
  rw [packet_value F _ (show Nonempty Unit from inferInstance)]
  refine (exp_log (hp (state (ray _ hx)))).symm.trans (congrArg exp (a.trans ?_))
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end PacketSystems.Lift
