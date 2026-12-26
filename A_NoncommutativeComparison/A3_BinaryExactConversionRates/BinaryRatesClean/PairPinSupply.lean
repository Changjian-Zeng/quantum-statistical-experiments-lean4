import PairPinLabel

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {A B : Sq I} {X Y : Packet (Fin 2)} {c p q r s : ℝ}

theorem row_bound {i j : Fin 2} (h : Exact X.val Y.val)
    (b : X.val i ≤ c • X.val j) : Y.val i ≤ c • Y.val j := by
  obtain ⟨Φ,f⟩ := h
  have a := (loewnerLE_iff_le _ _).mp (Φ.apply_loewnerLE ((loewnerLE_iff_le _ _).mpr b))
  rwa [← Complex.coe_smul,CPTPMap.apply_smul,f,f,Complex.coe_smul] at a

def Bound (i j : Fin 2) (c : ℝ) : Space → Prop := Quotient.lift (s := packetSetoid)
  (fun X => X.val i ≤ c • X.val j) (by
    intro X Y h
    change Mutual X Y at h
    exact propext ⟨row_bound h.1,row_bound h.2⟩)

theorem bound_tag (i j : Fin 2) (c : ℝ) (X : Packet (Fin 2)) :
    Bound i j c (tag X) ↔ X.val i ≤ c • X.val j := Iff.rfl

theorem bound_rel {x y : Space} {i j : Fin 2} (h : Rel x y) (b : Bound i j c x) :
    Bound i j c y := by
  obtain ⟨X,rfl⟩ := tag_surj x
  obtain ⟨Y,rfl⟩ := tag_surj y
  exact row_bound (rel_tag.mp h) b

theorem label_channel (ha : IsQuantumState A) (hb : IsQuantumState B) :
    ∃ Φ : CPTPMap (Unit ⊕ Unit) I, ∀ u v : ℝ,
      Φ.apply (fromBlocks (u • (1:Sq Unit)) 0 0 (v • (1:Sq Unit))) = u • A + v • B := by
  obtain ⟨T,t⟩ := constant_state_channel Unit A ha
  obtain ⟨S,g⟩ := constant_state_channel Unit B hb
  obtain ⟨Φ,f⟩ := fcJoin T S
  refine ⟨Φ,fun u v => ?_⟩
  rw [f,t,g]
  simp [fcLeft,fcRight,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_assoc,fromBlocks_mul_fromRows,fromCols_mul_fromRows,Complex.coe_smul]

omit [DecidableEq I] in
theorem row_state (ha : IsQuantumState A) (hb : IsQuantumState B) (h : s < r)
    (le : s • A ≤ r • B) : IsQuantumState ((r-s)⁻¹ • (r • B - s • A)) := by
  refine ⟨(Matrix.le_iff.mp le).smul (inv_nonneg.mpr (sub_nonneg.mpr h.le)),?_⟩
  rw [trace_smul,trace_sub,trace_smul,trace_smul,ha.2,hb.2]
  simp only [Complex.real_smul,mul_one,← Complex.ofReal_sub,← Complex.ofReal_mul,
    inv_mul_cancel₀ (sub_pos.mpr h).ne',Complex.ofReal_one]

theorem label_prepare {x : Space} (n : N x)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (a : p+r = 1) (b : q+s = 1) (h : p < q)
    (u : Bound 1 0 (q/p) x) (v : Bound 0 1 (r/s) x) :
    Rel (label p q hp hq + label r s hr hs) x := by
  obtain ⟨X,rfl⟩ := tag_surj x
  have st := (normal_tag X).mp n
  have le := smul_le_smul_of_nonneg_left ((bound_tag _ _ _ X).mp u) hp.le
  have ge := smul_le_smul_of_nonneg_left ((bound_tag _ _ _ X).mp v) hs.le
  rw [smul_smul,mul_div_cancel₀ _ hp.ne'] at le
  rw [smul_smul,mul_div_cancel₀ _ hs.ne'] at ge
  have ht := row_state (st 0) (st 1) (by linarith) ge
  have hv := row_state (st 1) (st 0) h le
  obtain ⟨Φ,f⟩ := label_channel ht hv
  have e : r-s = q-p := by linarith
  have det : q*r-p*s = q-p := by nlinarith
  rw [e] at f
  apply rel_tag.mpr
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · refine (f p r).trans ?_
    rw [smul_comm p,smul_comm r, ← smul_add]
    have t : p • (r • X.val 1 - s • X.val 0) + r • (q • X.val 0 - p • X.val 1) =
        (q*r-p*s) • X.val 0 := by module
    rw [t,det,inv_smul_smul₀ (sub_pos.mpr h).ne']
    rfl
  · refine (f q s).trans ?_
    rw [smul_comm q,smul_comm s, ← smul_add]
    have t : q • (r • X.val 1 - s • X.val 0) + s • (q • X.val 0 - p • X.val 1) =
        (q*r-p*s) • X.val 1 := by module
    rw [t,det,inv_smul_smul₀ (sub_pos.mpr h).ne']
    rfl

theorem bound_exists (x : Space) (i j : Fin 2) :
    ∃ c : ℝ, 1 < c ∧ Bound i j c x := by
  obtain ⟨X,rfl⟩ := tag_surj x
  have ran : LinearMap.range (X.val j).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (X.hp j).isUnit)
  obtain ⟨c,hc,le⟩ := calib_dominated (X.hp i).posSemidef (X.hp j).posSemidef
    (by rw [ran]; exact le_top)
  rw [Complex.coe_smul] at le
  exact ⟨c+2,by linarith,le.trans (smul_le_smul_of_nonneg_right
    (show c ≤ c+2 by linarith) (X.hp j).posSemidef.nonneg)⟩

theorem label_supply (x : Space) (n : N x) :
    ∃ a b c d ha hb hc hd, Rel (label a b ha hb + label c d hc hd) x := by
  obtain ⟨u,hu,a⟩ := bound_exists x 1 0
  obtain ⟨v,hv,b⟩ := bound_exists x 0 1
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have k : 0 < u*v-1 := by nlinarith
  let p := (v-1)/(u*v-1)
  let s := (u-1)/(u*v-1)
  have hp : 0 < p := div_pos (sub_pos.mpr hv) k
  have hs : 0 < s := div_pos (sub_pos.mpr hu) k
  refine ⟨p,u*p,v*s,s,hp,mul_pos up hp,mul_pos vp hs,hs,
    label_prepare n hp (mul_pos up hp) (mul_pos vp hs) hs ?_ ?_
      (lt_mul_of_one_lt_left hp hu) ?_ ?_⟩
  · unfold p s
    rw [← mul_div_assoc, ← add_div, div_eq_iff k.ne']
    ring
  · unfold p s
    rw [← mul_div_assoc, ← add_div, div_eq_iff k.ne']
    ring
  · rwa [mul_div_cancel_right₀ _ hp.ne']
  · rwa [mul_div_cancel_right₀ _ hs.ne']

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.row_bound
#print axioms PinnedRates.Faithful.Bound
#print axioms PinnedRates.Faithful.bound_tag
#print axioms PinnedRates.Faithful.bound_rel
#print axioms PinnedRates.Faithful.label_channel
#print axioms PinnedRates.Faithful.row_state
#print axioms PinnedRates.Faithful.label_prepare
#print axioms PinnedRates.Faithful.bound_exists
#print axioms PinnedRates.Faithful.label_supply