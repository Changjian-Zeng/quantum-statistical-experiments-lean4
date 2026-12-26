import TwinPinFlip
import BinaryPinClass
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

open JointGrid (Packet)
open QuantumCommon BlockDiagMemory QCert AnchorLift Real Matrix
variable {X Y : Packet (Fin 2)}

variable (hx : N (tag X)) (hy : N (tag Y))
    (a : fcLimit X.val Y.val {0} = 0) (b : fcLimit X.val Y.val {1} = 0)
    (nu : N U)

theorem power_check {d : ℝ} (f : Space →+* ℝ)
    (p : d < 1) (ne : d ≠ 0)
    (pos : ∀ x, N x → 0 < f x)
    (mono : ∀ {x y : Space}, Rel x y → d * f x ≤ d * f y)
    (form : ∀ (a b : ℝ) (ha : 0<a) (hb : 0<b), f (label a b ha hb) = a^d*b^(1-d)) :
    PowerTest d (fun X => f (tag X)) := by
  refine ⟨p,ne,fun X h => pos _ ((normal_tag X).mpr h),
    fun X Y => map_add f (tag X) (tag Y), fun X Y => map_mul f (tag X) (tag Y),
    ?_,fun {_ _} e => mono (rel_tag.mpr e)⟩
  intro X a b ha hb
  rw [tag_scale,map_mul,form]

include hx hy b in
theorem high_left {d : ℝ} (f : Space →+* ℝ)
    (p : d < 0)
    (mono : ∀ {x y : Space}, Rel x y → f y ≤ f x)
    (form : ∀ (a b : ℝ) (ha : 0<a) (hb : 0<b), f (label a b ha hb) = a^d*b^(1-d)) :
    f (tag Y) ≤ f (tag X) := by
  have pos (x : Space) (n : N x) : 0 < f x := zero_lt_one.trans_le
    ((map_one f).symm.trans_le (mono (forget_unit n)))
  have q := power_check f (p.trans zero_lt_one) p.ne pos
    (fun {_ _} h => mul_le_mul_of_nonpos_left (mono h) p.le) form
  have t := residual_power (X:=X) (Y:=Y) ((normal_tag X).mp hx) ((normal_tag Y).mp hy) b q
  exact le_of_not_gt (fun e => t.not_gt (mul_lt_mul_of_neg_left e p))

include hx hy a b nu in
theorem pass_power (f : Space →+* ℝ) (pos : ∀ x, 0 ≤ f x)
    (mono : ∀ {x y : Space}, Rel x y → f y ≤ f x) (p : 1 < f U) :
    f (tag Y) ≤ f (tag X) := by
  obtain ⟨d,h,form⟩ := class_power f pos mono nu p
  rcases h with h|h
  · exact high_left hx hy b f h mono form
  · have e := high_left (flip_norm hx) (flip_norm hy) (flip_limit a)
      (f.comp flipped) (sub_neg.mpr h) (fun {_ _} h => mono (flip_rel h)) (by
        intro a b ha hb
        rw [RingHom.comp_apply,flip_label,form,sub_sub_cancel,mul_comm])
    simpa only [RingHom.comp_apply,← flip_tag,flip_twice] using e

include hx hy b nu in
theorem pass_reverse (f : Space →+* ℝ) (pos : ∀ x, 0 ≤ f x)
    (mono : ∀ {x y : Space}, Rel x y → f x ≤ f y) (p : f U < 1) :
    f (tag X) ≤ f (tag Y) := by
  obtain ⟨d,h,form⟩ := class_reverse f pos mono nu p
  have q := power_check f h.2 h.1.ne' (fun _ n => read_positive f pos mono form n)
    (fun {_ _} r => mul_le_mul_of_nonneg_left (mono r) h.1.le) form
  have t := residual_power (X:=X) (Y:=Y) ((normal_tag X).mp hx) ((normal_tag Y).mp hy) b q
  exact le_of_mul_le_mul_left t h.1

include hx hy b in
theorem trace_right (f : Space →+ ℝ)
    (hd : ∀ x y, f (x*y) = mass 1 x * f y + f x * mass 1 y)
    (mono : ∀ {x y : Space}, Rel x y → f y ≤ f x) {c : ℝ} (p : 0 < c)
    (form : ∀ a b ha hb, f (label a b ha hb) = c*(b*log (b/a))) :
    f (tag Y) ≤ f (tag X) := by
  have q : TraceTest (fun X => f (tag X)/c) := by
    refine ⟨fun X Y => ?_,fun X Y h k => ?_,?_,fun {_ _} e =>
      div_le_div_of_nonneg_right (mono (rel_tag.mpr e)) p.le⟩
    · change f (tag X + tag Y) / c = _
      rw [map_add,add_div]
    · change f (tag X * tag Y) / c = _
      rw [hd,(normal_tag X).mpr h 1,(normal_tag Y).mpr k 1,one_mul,mul_one,add_comm,add_div]
    · intro X a b ha hb h
      have u : mass 1 (tag X) = 1 := by rw [mass_tag,h.2,Complex.one_re]
      rw [tag_scale,hd,label_one,form,u]
      field_simp
  have t := residual_trace (X:=X) (Y:=Y) ((normal_tag X).mp hx) ((normal_tag Y).mp hy) b q
  exact (div_le_div_iff_of_pos_right p).mp t

include hx hy a b nu in
theorem pass_trace (i : Fin 2) (D : Space →+ ℝ)
    (hd : ∀ a b, D (a*b) = mass i a * D b + D a * mass i b)
    (hs : ∀ (c : ℝ≥0) x, D (c • x) = (c:ℝ) * D x)
    (mono : ∀ {x y : Space}, Rel x y → D y ≤ D x) (p : 0 < D U) :
    D (tag Y) ≤ D (tag X) := by
  obtain ⟨c,pc,form⟩ := class_trace i D hd hs mono nu p
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
  · have e := trace_right (flip_norm hx) (flip_norm hy) (flip_limit a)
      (D.comp flipped.toAddMonoidHom) (by
        intro x y
        change D (flipped (x*y)) = mass 1 x * D (flipped y) + D (flipped x) * mass 1 y
        rw [map_mul,hd,flip_mass,flip_mass]) (fun {_ _} h => mono (flip_rel h)) pc (by
        intro a b ha hb
        change D (flipped (label a b ha hb)) = _
        rw [flip_label,form,ite_eq_left rfl])
    change D (flipped (flipped (tag Y))) ≤ D (flipped (flipped (tag X))) at e
    rwa [flip_twice,flip_twice] at e
  · exact trace_right hx hy b D hd mono pc (fun _ _ _ _ => by rw [form,ite_eq_right (by decide)])

end TwinPin
#print axioms TwinPin.power_check
#print axioms TwinPin.high_left
#print axioms TwinPin.pass_power
#print axioms TwinPin.pass_reverse
#print axioms TwinPin.trace_right
#print axioms TwinPin.pass_trace