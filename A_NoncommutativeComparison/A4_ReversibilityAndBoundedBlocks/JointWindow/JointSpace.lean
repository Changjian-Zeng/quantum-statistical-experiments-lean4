import JointRowsPair
import PulseRows
import JointAnchors
import PulseDirections

noncomputable section
namespace LieMemory
open Matrix NormedSpace JointOrdered
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d f h : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}

theorem joinBlock_range (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (a : Fin h) :
    hull (generators (pairedRows X Y) a) ≤ LinearMap.range ((joinLinear d f).restrictScalars ℝ) := by
  intro M hM
  apply hM
  · rintro _ ⟨⟨P,Q⟩,rfl⟩ _ ⟨⟨R,T⟩,rfl⟩
    exact ⟨(action P R,action Q T),joinBlock_action _ _ _ _⟩
  · rintro _ (rfl | ⟨i,rfl⟩)
    · exact ⟨(anchor (X a),anchor (Y a)),joinBlock_anchor (hx a) (hy a)⟩
    exact ⟨(direction (X a) (X i),direction (Y a) (Y i)),
      joinBlock_direction (hx a) (hx i) (hy a) (hy i)⟩

def pairedSubspace (X : Fin h → Space d) (Y : Fin h → Space f) (a : Fin h) :=
  (directions (pairedRows X Y) a).comap ((joinLinear d f).restrictScalars ℝ)

theorem paired_equiv (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (a : Fin h) :
    ∃ L : directions (pairedRows X Y) a ≃L[ℝ] pairedSubspace X Y a,
      ∀ w, joinBlock (L w).val.1 (L w).val.2 = w.val := by
  let V := directions (pairedRows X Y) a
  let W := pairedSubspace X Y a
  let F : W →ₗ[ℝ] V := {
    toFun w := ⟨joinBlock w.val.1 w.val.2,w.property⟩
    map_add' _ _ := Subtype.ext (joinBlock_add _ _ _ _)
    map_smul' _ _ := Subtype.ext (joinBlock_smul _ _ _) }
  have bij : Function.Bijective F := by
    constructor
    · intro u v huv
      have ht : joinBlock u.val.1 u.val.2 = joinBlock v.val.1 v.val.2 := congrArg Subtype.val huv
      exact Subtype.ext (Prod.ext (joinBlock_inj.mp ht).1 (joinBlock_inj.mp ht).2)
    · intro w
      have hw : w.val ∈ hull (generators (pairedRows X Y) a) := stable_subset _ _ w.property
      obtain ⟨q,hq⟩ := joinBlock_range hx hy a hw
      have hmem : q ∈ W := by
        change ((joinLinear d f).restrictScalars ℝ) q ∈ V
        rw [hq]
        exact w.property
      exact ⟨⟨q,hmem⟩,Subtype.ext hq⟩
  let L := (LinearEquiv.ofBijective F bij).toContinuousLinearEquiv
  exact ⟨L.symm,fun w => congrArg Subtype.val (L.apply_symm_apply w)⟩

theorem paired_self (X : Fin h → Space d) (Y : Fin h → Space f) (a : Fin h) :
    JointSelf (pairedSubspace X Y a) := by
  intro x
  exact joinBlock_hermitian.mp (directions_hermitian (pairedRows X Y) a x.property)

theorem paired_brackets (X : Fin h → Space d) (Y : Fin h → Space f) (a : Fin h) :
    ClosedBrackets (pairedSubspace X Y a) := by
  intro x y
  change joinBlock (action x.val.1 y.val.1) (action x.val.2 y.val.2) ∈ directions (pairedRows X Y) a
  rw [joinBlock_action]
  exact directions_closed _ _ _ x.property _ y.property

theorem paired_row {P Q C H : Space d} (hp : P.PosDef) (hq : Q.PosDef)
    (ha : anchor P = C + H) (hc : Commute C H) (hd : Commute C (direction P Q)) :
    Q = JointTransport.row C H (direction P Q) := by
  let c := exp ((1/2:ℝ) • C)
  let k := exp ((1/2:ℝ) • H)
  let e := exp (direction P Q)
  have ck : Commute c k := ((hc.smul_left (1/2:ℝ)).smul_right (1/2:ℝ)).exp_left.exp_right
  have ce : Commute c e := (hd.smul_left (1/2:ℝ)).exp_left.exp_right
  have part : phaseField P 1 = c*k := by
    rw [phaseField,one_smul]
    change exp ((1/2:ℝ) • anchor P) = _
    rw [ha,smul_add,Matrix.exp_add_of_commute _ _
      ((hc.smul_left (1/2:ℝ)).smul_right (1/2:ℝ))]
  have double : exp C = c*c := by
    unfold c
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ) + 1/2 = 1 by norm_num,one_smul]
  have hp₁ : (phaseField P 1)ᴴ = phaseField P 1 := by
    have h : (anchor P).IsHermitian := cfc_predicate Real.log _
    rw [phaseField,one_smul]
    exact (h.smul (star_trivial (1/2:ℝ))).exp.eq
  refine (pulseRow_one hp hq).symm.trans ?_
  rw [pulseRow,one_smul,hp₁,part,JointTransport.row,double]
  change c*k*e*(c*k) = c*c*k*e*k
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (c*k) e c, ← ce.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc c k c, ← ck.eq, ← Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
theorem paired_space (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (a : Fin h) :
    ∃ (W : Submodule ℝ (Pair (Fin d) (Fin f))) (C : Pair (Fin d) (Fin f))
      (H : W) (D : Fin h → W) (L : directions (pairedRows X Y) a ≃L[ℝ] W),
      (∀ w, joinBlock (L w).val.1 (L w).val.2 = w.val) ∧
      C.1.IsHermitian ∧ C.2.IsHermitian ∧ JointSelf W ∧ ClosedBrackets W ∧
      (∀ x : W, Commute C (x.val)) ∧
      (anchor (X a) = C.1 + H.val.1) ∧ (anchor (Y a) = C.2 + H.val.2) ∧
      (∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1) ∧
      (∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) := by
  let Z := pairedRows X Y
  let W := pairedSubspace X Y a
  obtain ⟨L,hl⟩ := paired_equiv hx hy a
  obtain ⟨c,hc,_⟩ := generated_center (H := anchor (Z a))
    (S := Set.range (fun j => direction (Z a) (Z j))) (generated_hermitian Z a)
  obtain ⟨C,hC⟩ := joinBlock_range hx hy a hc.center_mem
  change joinBlock C.1 C.2 = c at hC
  have herm : (joinBlock C.1 C.2).IsHermitian := by
    rw [hC]
    exact generated_hermitian Z a hc.center_mem
  have comm (x : W) : Commute C x.val := by
    have e : c * joinBlock x.val.1 x.val.2 = joinBlock x.val.1 x.val.2 * c :=
      hc.central _ x.property
    rw [← hC,← joinBlock_mul,← joinBlock_mul] at e
    exact Prod.ext (joinBlock_inj.mp e).1 (joinBlock_inj.mp e).2
  let H : W := L ⟨_, hc.anchor_part⟩
  have he : joinBlock H.val.1 H.val.2 = anchor (Z a) - c := hl _
  have eq : joinBlock (anchor (X a)) (anchor (Y a)) =
      joinBlock (C.1 + H.val.1) (C.2 + H.val.2) := by
    rw [joinBlock_anchor (hx a) (hy a),joinBlock_add,hC,he,add_sub_cancel]
    rfl
  obtain ⟨ex,ey⟩ := joinBlock_inj.mp eq
  have hd (i : Fin h) : (direction (X a) (X i), direction (Y a) (Y i)) ∈ W := by
    change joinBlock (direction (X a) (X i)) (direction (Y a) (Y i)) ∈ directions Z a
    rw [joinBlock_direction (hx a) (hx i) (hy a) (hy i)]
    exact stable_includes _ _ ⟨i,rfl⟩
  let D : Fin h → W := fun i => ⟨_,hd i⟩
  refine ⟨W,C,H,D,L,hl,(joinBlock_hermitian.mp herm).1,(joinBlock_hermitian.mp herm).2,
    paired_self X Y a,paired_brackets X Y a,comm,ex,ey,?_,?_⟩
  · intro i
    exact paired_row (hx a) (hx i) ex (congrArg Prod.fst (comm H).eq)
      (congrArg Prod.fst (comm (D i)).eq)
  · intro i
    exact paired_row (hy a) (hy i) ey (congrArg Prod.snd (comm H).eq)
      (congrArg Prod.snd (comm (D i)).eq)

end LieMemory
