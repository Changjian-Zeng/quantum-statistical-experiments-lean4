import PinRevEqualPower

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}
open WordFixed AnchorLift PinOrd
variable {G : Type} [Fintype G] [DecidableEq G]

def activeLift (w : L → ℝ) (a : L → Fin 2) (X : Packet (Fin 2)) : Packet L where
  D := X.D
  val i := CFC.sqrt (massPower (X.val (a i)) (-w i))
  hp i := form_sqrt_pos (mass_angle (X.hp _) _).2

variable {a : L → Fin 2}

theorem lift_sum (X Y : Packet (Fin 2)) :
    activeLift w a (X.sum Y) = (activeLift w a X).sum (activeLift w a Y) := by
  unfold activeLift Packet.sum
  congr 1
  funext i
  change CFC.sqrt (massPower (fromBlocks (X.val (a i)) 0 0 (Y.val (a i))) (-w i)) =
    blk (CFC.sqrt (massPower (X.val (a i)) (-w i))) (CFC.sqrt (massPower (Y.val (a i)) (-w i)))
  rw [PeakForms.power_direct_sum (X.hp _) (Y.hp _)]
  exact form_sqrt_sum (mass_angle (X.hp _) _).2 (mass_angle (Y.hp _) _).2

theorem lift_prod (X Y : Packet (Fin 2)) :
    activeLift w a (X.prod Y) = (activeLift w a X).prod (activeLift w a Y) := by
  unfold activeLift Packet.prod
  congr 1
  funext i
  change CFC.sqrt (massPower ((X.val (a i)) ⊗ₖ (Y.val (a i))) (-w i)) =
    CFC.sqrt (massPower (X.val (a i)) (-w i)) ⊗ₖ CFC.sqrt (massPower (Y.val (a i)) (-w i))
  rw [mass_product (X.hp _) (Y.hp _)]
  exact form_sqrt_prod (mass_angle (X.hp _) _).2 (mass_angle (Y.hp _) _).2

theorem lift_scalar (x : Fin 2 → ℝ) :
    activeLift w a (scalarInput x) = lineTest w (fun i => x (a i)) := by
  unfold activeLift scalarInput packetOf lineTest shiftBy Packet.one
  congr 1
  funext i
  change CFC.sqrt (massPower (exp (x (a i)) • (1:Sq Unit)) (-w i)) =
    exp (-w i * x (a i) / 2) • (1:Sq Unit)
  rw [mass_exp,root_line]

theorem lift_unitary (X Y : Packet (Fin 2)) (U : Matrix Y.D X.D ℂ) (hu : Uᴴ*U = 1)
    (hv : U*Uᴴ = 1) (e : ∀ i, U * X.val i = Y.val i * U) :
    ∀ i, U * (show Sq X.D from (activeLift w a X).val i) =
      (show Sq Y.D from (activeLift w a Y).val i) * U := by
  intro i
  exact form_sqrt_unitary (mass_angle (X.hp (a i)) (w i)).2
    (mass_angle (Y.hp (a i)) (w i)).2 hu hv
    (mass_intertwine (X.hp _).posSemidef (Y.hp _).posSemidef (e _) _)

theorem lift_step {A B : Sq D} (ha : A.PosDef) (hb : B.PosDef) (e : A ≤ B)
    {s : ℝ} (hs : -1 < s) (ne : s ≠ 0) :
    Step (CPTPMap.id D) (CFC.sqrt (massPower A (-s))) (CFC.sqrt (massPower B (-s))) s := by
  constructor
  · rintro rfl
    rw [CPTPMap.id_apply,associated,associated,form_root_gram (mass_angle ha 1).2,
      form_root_gram (mass_angle hb 1).2,mass_unit ha,mass_unit hb,
      plus_inv_inv ha,plus_inv_inv hb]
    exact e
  intro hu
  apply (JointLift.test_iff hu).mpr
  intro I fi di T ht
  rw [amp_id]
  constructor
  · intro h
    apply statistic_le_gram _ hu ht
    rw [form_root_gram (mass_angle ha s).2,form_root_gram (mass_angle hb s).2]
    exact (fractional_order ha hb e h hu).1
  intro h
  apply statistic_le_gram _ hu ht
  rw [form_root_gram (mass_angle ha s).2,form_root_gram (mass_angle hb s).2]
  exact (fractional_order ha hb e (neg_pos.mpr h) (by linarith)).2

theorem lift_mono (hw : ClosedPowers w) {X Y : Fin 2 → Sq D}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (h : ∀ i, X i ≤ Y i) :
    Through w (activeLift w a (packetOf X hx)) (activeLift w a (packetOf Y hy)) :=
  ⟨CPTPMap.id D,fun i => lift_step (hx (a i)) (hy (a i)) (h (a i)) (hw i).1 (hw i).2.2⟩

variable [Fintype L] [DecidableEq L] {f : Packet L → ℝ}

theorem lift_ordinary (hw : ClosedPowers w) (r : ClosedReading w f) (a : L → Fin 2) :
    ∃ c, Ordinary c (fun X => f (activeLift w a X)) ∧ ∑ i, c i = 1 := by
  let c := fun j => ∑ i, if a i = j then coeff w f i else 0
  have e (x : Fin 2 → ℝ) : ∑ i, x (a i) * coeff w f i = ∑ j, x j * c j := by
    simp only [c,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 2))]
    simp
  have d : ∑ j, c j = 1 := by simpa only [one_mul,axis_sum r] using (e (fun _ => 1)).symm
  refine ⟨c,⟨?_,d.symm ▸ one_pos,fun X h => r.pos _ h,?_,?_,?_,?_,?_⟩,d⟩
  · intro j
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact axis_nonneg r i
    exact le_rfl
  · intro X Y
    rw [lift_sum,r.add]
  · intro X Y
    rw [lift_prod,r.mul]
  · intro x
    rw [lift_scalar,axis_formula r,e]
  · intro X Y U hu hv he
    exact r.unitary U hu hv (lift_unitary X Y U hu hv he)
  · intro E fe de X Y hx hy h
    exact r.mono (lift_mono hw hx hy h)

end PinRev
#print axioms PinRev.activeLift
#print axioms PinRev.lift_sum
#print axioms PinRev.lift_prod
#print axioms PinRev.lift_scalar
#print axioms PinRev.lift_unitary
#print axioms PinRev.lift_step
#print axioms PinRev.lift_mono
#print axioms PinRev.lift_ordinary