import PinDiffBase

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

open RegularBridge JointGrid SingleSign

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem diff_id {Φ : CPTPMap I I} {A B : Sq I}
    (g : Full Φ A B s t) (e : ∀ T, Φ.apply T = T) :
    Full (CPTPMap.id I) A B s t := by
  intro J _ _
  apply (g J).congr
  intro T
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [amp_apply,e,amp_id]
  rfl

theorem diff_move {A B : Sq I} (h : s < 1)
    (g : Full (CPTPMap.id I) A B s t) (e : J ≃ I) :
    Full (CPTPMap.id J) (A.submatrix e e) (B.submatrix e e) s t := by
  apply diff_id (g.move h e e)
  intro T
  have p := relabel_apply e e (CPTPMap.id I) (T.submatrix e.symm e.symm)
  rw [CPTPMap.id_apply] at p
  simpa using p

theorem diff_identity_tensor {A B : Sq I} (h : s < 1)
    (g : Full (CPTPMap.id I) A B s t) (n : ℕ) :
    Full (CPTPMap.id (Fin n → I)) (tensorPowerMat A n) (tensorPowerMat B n) s (n*t) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,tensor_zero,tensor_zero]
    exact full_self 1 _
  | succ n ih =>
    have l := diff_move h (diff_id (g.push h (tensorPowerMat A n)) (amp_id I))
      (Equiv.prodComm I (Fin n → I))
    rw [kron_comm,kron_comm] at l
    have r := diff_id (ih.push h B) (amp_id _)
    have c := diff_id (l.trans r) (fun T => by
      rw [CPTPMap.comp_apply,CPTPMap.id_apply,CPTPMap.id_apply])
    rw [split_tensor,split_tensor,Nat.cast_succ,add_mul,one_mul,add_comm _ t]
    exact diff_move h c (splitFirst I n)

theorem diff_one (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    tensorPowerMat (1 : Sq I) n = 1 := by
  induction n with
  | zero => exact tensor_zero _
  | succ n ih => rw [split_tensor,ih,one_kronecker_one,submatrix_one_equiv]

theorem diff_tail [Finite L] (hw : OpenPowers w) (Y : Packet (Option L)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ n : ℕ, ∀ i,
      Full (CPTPMap.id (Fin n → Y.D)) 1 (tensorPowerMat (Y.val (some i)) n) (w i) (n*t) := by
  have b : ∀ᶠ t : ℝ in atTop, ∀ i, Full (CPTPMap.id Y.D) 1 (Y.val (some i)) (w i) t := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,p⟩ : ∃ r, Full (CPTPMap.id Y.D) 1 (Y.val (some i)) (w i) r := by
      rcases lt_or_gt_of_ne (hw i).2.2 with neg|pos
      · exact negative_identity neg Matrix.PosDef.one (Y.hp _)
      · exact positive_identity pos (hw i).2.1 Matrix.PosDef.one (Y.hp _)
    exact (eventually_ge_atTop r).mono (fun _ h => p.mono h)
  obtain ⟨t,v,u⟩ := ((eventually_ge_atTop 0).and b).exists
  refine ⟨t,v,fun n i => ?_⟩
  simpa only [diff_one] using diff_identity_tensor (hw i).2.1 (u i) n

end PinnedRates
#print axioms PinnedRates.diff_id
#print axioms PinnedRates.diff_move
#print axioms PinnedRates.diff_identity_tensor
#print axioms PinnedRates.diff_one
#print axioms PinnedRates.diff_tail