import Strict
import Views
import TargetPair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

variable {t : ℝ}

theorem first_split (ht : 0 < t) :
    let q := (1-noise) • sandTrace (tilt large small (1/2)) (two large small) t +
              noise • sandTrace (two rare freq) (two freq rare) t
    sandTrace leftR leftS t = q ∧ sandTrace leftS leftR t = q := by
  have hp : 0 < noise := by norm_num [noise]
  have hq : 0 < 1-noise := by norm_num [noise]
  have h1 : 0 < rare := by norm_num [rare,noise]
  have h2 : 0 < freq := by norm_num [freq,rare,noise]
  have hf := two_pos h1 h2
  have hg := two_pos h2 h1
  have p : (tilt large small (1/2)).PosDef :=
    rot_pos (h := 1/2) (by norm_num) (by norm_num) target_pos
  have e := sym_tilt (x:=large) (y:=small) (h:=1/2)
    (by norm_num [large,noise]) (by norm_num [small,noise]) (by norm_num) (by norm_num) t
  have f := sym_tilt h2 h1 (h:=1) (by norm_num) (by norm_num) t
  rw [tilt_one] at f
  constructor
  · rw [leftR,leftS,sandTrace_blk (scale_posDef p hq) (scale_posDef target_pos hq)
      (scale_posDef hf hp) (scale_posDef hg hp), sandTrace_scale p target_pos hq ht,
      sandTrace_scale hf hg hp ht]
  · rw [leftS,leftR,sandTrace_blk (scale_posDef target_pos hq) (scale_posDef p hq)
      (scale_posDef hg hp) (scale_posDef hf hp), sandTrace_scale target_pos p hq ht,
      sandTrace_scale hg hf hp ht,e,f]

theorem reverse_left (ht : 0 < t) : renyi leftS leftR t = renyi leftR leftS t := by
  unfold renyi
  rw [(first_split ht).1,(first_split ht).2]

theorem reverse_right (t : ℝ) : renyi rightS rightR t = renyi rightR rightS t := by
  unfold renyi
  rw [rightS,rightR,sym_tilt (x:=freq) (y:=rare) (h:=noise)
    (by norm_num [freq,rare,noise]) (by norm_num [rare,noise])
    (by norm_num [noise]) (by norm_num [noise])]

theorem compare_experiments (ht : 0 < t) :
    let x := (sandTrace leftR leftS t).re
    let y := (sandTrace rightR rightS t).re
    (1 < t → 1 < y ∧ y < x) ∧ (t < 1 → y < 1 ∧ x < y) := by
  have hr : 0 < rare := by norm_num [rare,noise]
  have hf : rare < freq := by norm_num [freq,rare,noise]
  have hg : freq + rare = 1 := by unfold freq; ring
  have hp : 0 < noise := by norm_num [noise]
  have hq : noise < 1 := by norm_num [noise]
  have a := two_strict (x:=large) (y:=small) (h:=1/2) (by norm_num [small,noise])
    (by norm_num [small,large,noise]) (by unfold large small; ring)
    (by norm_num) (by norm_num) ht
  have b := two_strict hr hf hg hp hq.le ht
  have c := chord_at (hr.trans hf) hr hg hp.le hq.le ht
  dsimp only [rightR,rightS]
  rw [(first_split ht).1,Complex.add_re,Complex.smul_re,Complex.smul_re]
  simp only [smul_eq_mul]
  constructor
  · intro h
    refine ⟨b.1 h,lt_of_le_of_lt (c.1 h) ?_⟩
    linarith only [mul_lt_mul_of_pos_left (a.1 h) (sub_pos.mpr hq)]
  · intro h
    refine ⟨b.2 h,lt_of_lt_of_le ?_ (c.2 h)⟩
    linarith only [mul_lt_mul_of_pos_left (a.2 h) (sub_pos.mpr hq)]

theorem all_orders (ht : 0 < t) (ht' : t ≠ 1) :
    renyi rightR rightS t < renyi leftR leftS t ∧ 0 < renyi rightR rightS t := by
  have e := compare_experiments ht
  have x := (sandTrace_real leftR_valid.1 leftS_valid.1 t).1
  have y := (sandTrace_real rightR_valid.1 rightS_valid.1 t).1
  unfold renyi
  rcases lt_or_gt_of_ne ht' with h|h
  · obtain ⟨a,b⟩ := e.2 h
    exact ⟨by rw [div_eq_mul_inv,div_eq_mul_inv]
              exact mul_lt_mul_of_neg_right (Real.log_lt_log x b) (by simpa only [one_div] using div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr h)),
      div_pos_of_neg_of_neg (Real.log_neg y a) (sub_neg.mpr h)⟩
  · obtain ⟨a,b⟩ := e.1 h
    exact ⟨(div_lt_div_iff_of_pos_right (sub_pos.mpr h)).mpr (Real.log_lt_log y b),
      div_pos (Real.log_pos a) (sub_pos.mpr h)⟩

end QCert

#print axioms QCert.first_split
#print axioms QCert.reverse_left
#print axioms QCert.reverse_right
#print axioms QCert.compare_experiments
#print axioms QCert.all_orders
