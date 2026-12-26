import PairPinRead
import PairPinRay
import PairPinReserve

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

theorem identical_unit {X : Packet (Fin 2)} (n : N (tag X)) (e : X.val 0 = X.val 1) :
    tag X = 1 := by
  have st := (normal_tag X).mp n
  have f : Rel (tag X) (tag (Packet.one (Fin 2))) := forget_unit n
  apply tag_eq.mpr
  refine ⟨rel_tag.mp f,?_⟩
  obtain ⟨Φ,h⟩ := constant_state_channel Unit _ (st 0)
  have k := h (1:Sq Unit)
  rw [show (1:Sq Unit).trace = 1 by simp, one_smul] at k
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · exact k
  · exact k.trans e

theorem label_edge {x : Space} (n : N x) (ne : x ≠ 1) :
    ∃ p q r s : ℝ, ∃ hp : 0 < p, ∃ hq : 0 < q, ∃ hr : 0 < r, ∃ hs : 0 < s,
      p+r = 1 ∧ q+s = 1 ∧ p < q ∧ Bound 1 0 (q/p) x ∧ Bound 0 1 (r/s) x ∧
      ∃ k : ℝ≥0, 0 < k ∧ k < 1 ∧
        Rel x (k • (label p q hp hq + label r s hr hs) + (1-k) • (1:Space)) := by
  obtain ⟨X,rfl⟩ := tag_surj x
  have st := (normal_tag X).mp n
  have d : X.val 0 ≠ X.val 1 := fun e => ne (identical_unit n e)
  have : Nonempty X.D := by
    by_contra! h
    exact d (Subsingleton.elim _ _)
  obtain ⟨u,hu,lu,E,he,e,f⟩ := point_read (X.hp 1) (X.hp 0) (st 1) (st 0) d.symm
  obtain ⟨v,hv,lv,F,hf,g,j⟩ := point_read (X.hp 0) (X.hp 1) (st 0) (st 1) d
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have k : 0 < u*v-1 := by nlinarith
  let p := (v-1)/(u*v-1)
  let s := (u-1)/(u*v-1)
  have hp : 0 < p := div_pos (sub_pos.mpr hv) k
  have hs : 0 < s := div_pos (sub_pos.mpr hu) k
  have a : p + v*s = 1 := by
    unfold p s
    rw [← mul_div_assoc, ← add_div, div_eq_iff k.ne']
    ring
  have b : u*p + s = 1 := by
    unfold p s
    rw [← mul_div_assoc, ← add_div, div_eq_iff k.ne']
    ring
  refine ⟨p,u*p,v*s,s,hp,mul_pos up hp,mul_pos vp hs,hs,a,b,
    lt_mul_of_one_lt_left hp hu,?_,?_,?_⟩
  · rw [mul_div_cancel_right₀ _ hp.ne']
    exact lu
  · rw [mul_div_cancel_right₀ _ hs.ne']
    exact lv
  apply label_read n hp (mul_pos up hp) (mul_pos vp hs) hs a b (he.smul hp.le) (hf.smul hs.le)
  · rw [Matrix.smul_mul,trace_smul,f,Complex.real_smul,mul_one]
  · rw [Matrix.smul_mul,trace_smul,g,Complex.real_smul,← Complex.ofReal_mul,mul_comm]
  · rw [Matrix.smul_mul,trace_smul,e,Complex.real_smul,← Complex.ofReal_mul,mul_comm]
  · rw [Matrix.smul_mul,trace_smul,j,Complex.real_smul,mul_one]

theorem pin_edge {x : Space} (n : N x) (ne : x ≠ 1) :
    ∃ U : Space, N U ∧ Rel U x ∧
      (∃ a : ℝ≥0, 0 < a ∧ a < 1 ∧ Rel x (a • U + (1-a) • (1:Space))) ∧
      (∀ y, N y → (∀ (i j : Fin 2) (c : ℝ), Bound i j c x → Bound i j c y) → Rel U y) ∧
      (∃ k : ℝ≥0, 0 < k ∧ Rel (U^3 + k • (1:Space)) ((1+k) • U)) := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,a,b,h,u,v,t⟩ := label_edge n ne
  let U := label p q hp hq + label r s hr hs
  have m : Rel U x := label_prepare n hp hq hr hs a b h u v
  refine ⟨U,fun i => (mass_eq i m).trans (n i),m,t,?_,label_reserve hp hq hr hs a b h⟩
  intro y hy l
  exact label_prepare hy hp hq hr hs a b h (l _ _ _ u) (l _ _ _ v)

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.identical_unit
#print axioms PinnedRates.Faithful.label_edge
#print axioms PinnedRates.Faithful.pin_edge