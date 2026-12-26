import BinaryPinPower

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon BlockDiagMemory QCert AnchorLift Real
open JointGrid (Packet)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000

theorem axis_linear (f g : ℝ → ℝ) (add : ∀ s t, g (s+t) = g s + g t)
    (p : ∀ t, f t + exp t * g t = 0) (q : ∀ t, 0 ≤ f t + g t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, f t = exp t * (c*t) ∧ g t = -(c*t) := by
  have n (t : ℝ) (ht : 0 ≤ t) : 0 ≤ -g t := by
    rcases ht.eq_or_lt with rfl|lt
    · have z := add 0 0
      rw [zero_add] at z
      linarith only [z]
    · have u := one_lt_exp_iff.mpr lt
      by_contra! e
      nlinarith only [q t,p t,mul_pos (sub_pos.mpr u) (show 0 < g t by linarith)]
  refine ⟨-g 1,n _ zero_le_one,fun t => ?_⟩
  have k := AnchorRates.positive_additive (fun s => -g s)
    (fun s v => by rw [add,neg_add]) n t
  have a : g t = -(-g 1 * t) := by rw [← k,neg_neg]
  have b := p t
  rw [a,mul_neg] at b
  exact ⟨by linarith only [b],a⟩

variable (i : Fin 2) (D : Space →+ ℝ)
    (hd : ∀ a b, D (a*b) = mass i a * D b + D a * mass i b)
    (hs : ∀ (c : ℝ≥0) a, D (c • a) = (c:ℝ) * D a)
    (mono : ∀ {x y}, Rel x y → D y ≤ D x)
include hd hs mono

theorem trace_form :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a b ha hb, D (label a b ha hb) =
      c*(if i=0 then a * log (a/b) else b * log (b/a)) := by
  have one : D 1 = 0 := by
    have e := hd 1 1
    rw [map_one,one_mul,one_mul,mul_one] at e
    linarith only [e]
  have diag (a : ℝ) (ha : 0 < a) : D (label a a ha ha) = 0 := by
    let r : ℝ≥0 := ⟨a,ha.le⟩
    have hr : 0 < r := ha
    rw [show label a a ha ha = r • (1:Space) from label_diag hr,hs,one,mul_zero]
  have q (t : ℝ) : 0 ≤ D (axis t) + D (other t) := by
    simpa only [diag,map_add] using mono (axis_merge t)
  have p (t : ℝ) := hd (axis t) (other t)
  have a0 (t : ℝ) : mass 0 (axis t) = exp t := label_zero _ _ _ _
  have a1 (t : ℝ) : mass 1 (axis t) = 1 := label_one _ _ _ _
  have b0 (t : ℝ) : mass 0 (other t) = 1 := label_zero _ _ _ _
  have b1 (t : ℝ) : mass 1 (other t) = exp t := label_one _ _ _ _
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · obtain ⟨c,hc,e⟩ := axis_linear (fun t => D (axis t)) (fun t => D (other t))
      (by intro s t; rw [other_add,hd,b0,b0,mul_one,one_mul,add_comm])
      (by intro t; specialize p t; rw [axis_pair,diag,a0,b0,mul_one] at p; exact (add_comm _ _).trans p.symm) q
    refine ⟨c,hc,fun a b ha hb => ?_⟩
    rw [label_axes a b ha hb,hd,a0,b0,(e _).1,(e _).2,exp_log ha,if_pos rfl,log_div ha.ne' hb.ne']
    ring
  · obtain ⟨c,hc,e⟩ := axis_linear (fun t => D (other t)) (fun t => D (axis t))
      (by intro s t; rw [axis_add,hd,a1,a1,mul_one,one_mul,add_comm])
      (by intro t; specialize p t; rw [axis_pair,diag,a1,b1,one_mul,mul_comm] at p; exact p.symm)
      (fun t => (q t).trans_eq (add_comm _ _))
    refine ⟨c,hc,fun a b ha hb => ?_⟩
    rw [label_axes a b ha hb,hd,a1,b1,(e _).1,(e _).2,exp_log hb,if_neg (by decide),log_div hb.ne' ha.ne']
    ring

theorem class_trace {x : Space} (hx : N x) (ne : 0 < D x) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b ha hb, D (label a b ha hb) =
      c*(if i=0 then a * log (a/b) else b * log (b/a)) := by
  obtain ⟨c,hc,f⟩ := trace_form i D hd hs mono
  refine ⟨c,lt_of_le_of_ne hc ?_,f⟩
  rintro rfl
  obtain ⟨a,b,s,t,ha,hb,hs',ht,p⟩ := label_supply x hx
  have v := mono p
  rw [map_add,f,f,zero_mul,zero_mul,add_zero] at v
  exact ne.not_ge v

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.axis_linear
#print axioms PinnedRates.Faithful.trace_form
#print axioms PinnedRates.Faithful.class_trace
