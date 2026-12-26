import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert JointGrid CongruentForms PeakForms SingleSign RegularBridge WindowBridge
open QuantumCommon BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {L : Type} {F : ∀ W : Packet L, Sq W.D} {a : ℝ}

def raisedRead (a : ℝ) (F : ∀ W : Packet L, Sq W.D) (X : Packet L) : Sq X.D :=
  massPower (F X) a⁻¹

theorem raised_compatible (ha : 0 < a) (pos : ∀ X, (F X).PosDef)
    (add : ∀ X Y, F (X.sum Y) = fromBlocks (F X) 0 0 (F Y))
    (unitary : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ i, U * X.val i = Y.val i * U) → U * F X = F Y * U)
    (scale : ∀ (X : Packet L) {t : ℝ} (ht : 0 < t),
      F (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) = t^a • F X)
    (tensor : ∀ (X : Packet L) (n : ℕ), F (X.tensor n) = tensorPowerMat (F X) n) :
    PeakForms.Compatible (raisedRead a F) where
  pos X := by
    obtain ⟨P,x,p,hx,e⟩ := mass_spectrum (pos X)
    rw [raisedRead, ← e, mass_power p hx]
    exact eval_definite (fun i => (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg)
      p.total (fun i => rpow_pos_of_pos (hx i) _)
  add X Y := by
    rw [raisedRead, add X Y]
    exact JointLift.mass_blocks (pos X).posSemidef (pos Y).posSemidef a⁻¹
  unitary X Y U h k e :=
    mass_intertwine (pos X).posSemidef (pos Y).posSemidef (unitary X Y U h k e) a⁻¹
  scale := fun X {t} ht => by
    rw [raisedRead, scale X ht]
    change massPower (t^a • F X) a⁻¹ = t • massPower (F X) a⁻¹
    rw [mass_rescale (pos X).posSemidef _ (rpow_nonneg ht.le a), ← rpow_mul ht.le,
      mul_inv_cancel₀ ha.ne', rpow_one]
  tensor X n := by
    rw [raisedRead, tensor X n]
    exact mass_tensor (pos X) a⁻¹ n

theorem raised_peak (ha : 0 < a) (X : Packet L) [Nonempty X.D] (p : (F X).PosDef) :
    topValue (raisedRead a F) a X = topValue F 1 X := by
  obtain ⟨P,x,_,q,t,hx,_,e,_⟩ := joint_spectrum p p.posSemidef rfl
  have w : binEval P (fun i => x i ^ a⁻¹) = raisedRead a F X := by
    rw [raisedRead, ← e, mass_power q hx]
  have r : peak (fun i => x i ^ a⁻¹) = peak x ^ a⁻¹ := by
    refine le_antisymm (peak_le fun i => rpow_le_rpow (hx i).le (le_peak x i)
      (inv_pos.mpr ha).le) ?_
    obtain ⟨i,hi⟩ := peak_attained x
    rw [hi]
    exact le_peak (fun j => x j ^ a⁻¹) i
  rw [topValue_eval q t (fun i => rpow_nonneg (hx i).le _) w,
    topValue_eval q t (fun i => (hx i).le) e, r, rpow_inv_rpow (peak_pos hx).le ha.ne', rpow_one]

end TargetForms
#print axioms TargetForms.raisedRead
#print axioms TargetForms.raised_compatible
#print axioms TargetForms.raised_peak
