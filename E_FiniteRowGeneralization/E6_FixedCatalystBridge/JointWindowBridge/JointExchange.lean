import JointPatch
import JointReturnSeq
import JointSpace
import JointSchedule
import JointSmoothSites

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory JointOrdered
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d f h b c : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {r ε : ℝ} {a : Fin h}

/-- Both measurements use the very same finite family of test functions. -/
def PulseAgreement (X : Fin h → Space d) (Y : Fin h → Space f)
    (a : Fin h) (ε r : ℝ) : Prop :=
  ∀ (P : LineData d) (Q : LineData f), CommonSchedule X Y a ε P Q →
    logOffset (lineShift (X a) P) = r * logOffset (lineShift (Y a) Q)

theorem joint_dimension {A : Space d} (hA : IsFaithfulState A) : NeZero d := by
  constructor
  intro e
  subst d
  have t := hA.2
  simp [Matrix.trace] at t

set_option maxHeartbeats 1250000 in
theorem common_response (hx : ∀ i, IsFaithfulState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (a : Fin h) (he : 0 < ε) :
    ∃ (W : Submodule ℝ (Pair (Fin d) (Fin f))) (C : Pair (Fin d) (Fin f))
      (H : W) (D : Fin h → W) (U : Set W),
      C.1.IsHermitian ∧ C.2.IsHermitian ∧ JointSelf W ∧ ClosedBrackets W ∧
      (∀ x : W, Commute C (x.val)) ∧
      (∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1) ∧
      (∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) ∧
      IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∃ (P : LineData d) (Q : LineData f), CommonSchedule X Y a ε P Q ∧
        lineShift (X a) P = C.1 + x.val.1 ∧ lineShift (Y a) Q = C.2 + x.val.2 := by
  let _ : NeZero d := joint_dimension (hx a)
  let _ : NeZero f := joint_dimension (hy a)
  have xp (i) := (hx i).1
  have yp (i) := (hy i).1
  obtain ⟨W,C,H,D,L,hl,hc,hd,self,br,cent,ax,ay,ex,ey⟩ := paired_space xp yp a
  obtain ⟨V,op,ne,img⟩ := smooth_full_sites (pairedRows X Y) a he
  let T := L.toHomeomorph.trans (Homeomorph.addLeft H)
  refine ⟨W,C,H,D,T '' V,hc,hd,self,br,cent,ex,ey,T.isOpenMap _ op,ne.image T,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨R,hR,e⟩ := img w hw
  obtain ⟨P,Q,s,g⟩ := projected_schedule xp yp hR
  have pair := joinBlock_inj.mp (g.trans (e.trans (hl w).symm))
  refine ⟨P,Q,s,?_,?_⟩
  · rw [lineShift,ax,pair.1,add_assoc]
    rfl
  · rw [lineShift,ay,pair.2,add_assoc]
    rfl

theorem PulseAgreement.blocks (test : PulseAgreement X Y a ε r)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (he : 0 < ε) : ExchangeBlocks X Y r := by
  let _ : NeZero d := joint_dimension (hx a)
  let _ : NeZero f := joint_dimension (hy a)
  obtain ⟨W,C,H,D,U,hc,hd,self,br,cent,ex,ey,op,ne,img⟩ := common_response hx hy a he
  refine joint_patch_blocks W C ⟨hc,hd⟩ self br cent op ne ?_ H D ex ey
    (fun i => (hx i).2) diff
  intro x h
  obtain ⟨P,Q,s,ep,eq⟩ := img x h
  have left : Commute C.1 x.val.1 := congrArg Prod.fst (cent x).eq
  have right : Commute C.2 x.val.2 := congrArg Prod.snd (cent x).eq
  have e := test P Q s
  rw [logOffset,logOffset,ep,eq,Matrix.exp_add_of_commute _ _ left,
    Matrix.exp_add_of_commute _ _ right,mul_neg,neg_inj] at e
  exact e

theorem varying_agreement (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hr : 0 < r) (F : VaryingSeq X Y r) (R : VaryingSeq Y X r⁻¹) (a : Fin h) (ε : ℝ) :
    PulseAgreement X Y a ε r :=
  fun _ _ hp => F.equal R hx hy hr hp.paired

theorem pulse_exchange (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) (a : Fin h) (he : 0 < ε) :
    PulseAgreement X Y a ε r ↔ ExchangeBlocks X Y r := by
  refine ⟨fun p => p.blocks hx hy diff he,fun h => ?_⟩
  obtain ⟨F,R⟩ := h.varying hx hy
  exact varying_agreement hx hy hr F R a ε

theorem varying_exchange (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) :
    VaryingSeq X Y r ∧ VaryingSeq Y X r⁻¹ ↔ ExchangeBlocks X Y r := by
  refine ⟨fun h => ?_,fun e => e.varying hx hy⟩
  exact (varying_agreement hx hy hr h.1 h.2 diff.choose 1).blocks hx hy diff zero_lt_one

theorem ordinary_exchange (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (hr : 0 < r) :
    OrdinarySeq X Y r ∧ OrdinarySeq Y X r⁻¹ ↔ ExchangeBlocks X Y r :=
  ⟨fun h => (varying_exchange hx hy diff hr).mp ⟨h.1.varying,h.2.varying⟩,
    fun e => e.ordinary hx hy⟩

theorem specified_exchange (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (diff : ∃ i j, X i ≠ X j) (hr : 0 < r)
    {A : Fin h → Space b} {B : Fin h → Space c} (ha : Admissible A) (hb : Admissible B) :
    SpecifiedSeq X Y A r ∧ SpecifiedSeq Y X B r⁻¹ ↔ ExchangeBlocks X Y r :=
  ⟨fun h => (varying_exchange hx hy diff hr).mp ⟨h.1.varying ha,h.2.varying hb⟩,
    fun e => e.specified hx hy A B⟩

end LieMemory
