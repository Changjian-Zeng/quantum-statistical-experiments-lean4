import ReadbackTests

/-! One compact family, all query points, all thresholds from log 4. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {V : Set (Fin m → ℂ)} {w : Fin m → ℂ}

theorem eval_radial (c : ℝ) (p : MvPolynomial (Fin m) ℂ) :
    ∃ q : MvPolynomial (Fin m) ℂ, ∀ z : Fin m → ℂ,
      MvPolynomial.eval (c • z) p = MvPolynomial.eval z q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun z => by simp only [map_add,ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    exact ⟨a*(MvPolynomial.C (c:ℂ)*MvPolynomial.X i),fun z => by
      simp only [map_mul,ha,MvPolynomial.eval_C,MvPolynomial.eval_X,Pi.smul_apply,Complex.real_smul]⟩

theorem hull_radial {c : ℝ} (hc : 0 < c) :
    c • w ∈ vectorHull ((fun v => c • v) '' V) ↔ w ∈ vectorHull V := by
  constructor
  · intro h p b hb
    obtain ⟨q,hq⟩ := eval_radial c⁻¹ p
    have e (z : Fin m → ℂ) : MvPolynomial.eval z p = MvPolynomial.eval (c • z) q := by
      simpa only [inv_smul_smul₀ hc.ne'] using hq (c • z)
    rw [e]
    exact h q b (by rintro _ ⟨v,hv,rfl⟩; rw [← e]; exact hb v hv)
  · intro h p b hb
    obtain ⟨q,hq⟩ := eval_radial c p
    rw [hq]
    exact h q b (fun z hz => by rw [← hq]; exact hb _ (mem_image_of_mem _ hz))

theorem hull_radius {b : ℝ} (hb : 0 ≤ b) (hv : ∀ z ∈ V, ‖z‖ ≤ b)
    (h : w ∈ vectorHull V) : ‖w‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_
  simpa only [MvPolynomial.eval_X] using h (MvPolynomial.X i) b
    (fun z hz => by simpa only [MvPolynomial.eval_X] using (norm_le_pi_norm z i).trans (hv z hz))

theorem strict_radius {d R : ℝ} (hd : 0 < d) (hr : 0 < R) :
    StrictMono (fun t : ℝ => t / (d * (R + max R t))) := by
  intro a b hab
  have pos (x : ℝ) := mul_pos hd (add_pos hr (hr.trans_le (le_max_left R x)))
  dsimp only
  rw [div_lt_div_iff₀ (pos a) (pos b)]
  have main : a * max R b ≤ b * max R a := by
    rcases le_total b R with h|h
    · rw [max_eq_left h,max_eq_left (hab.le.trans h)]
      exact mul_le_mul_of_nonneg_right hab.le hr.le
    · rw [max_eq_right h,mul_comm a b]
      exact mul_le_mul_of_nonneg_left (le_max_right R a) (hr.le.trans h)
  have key := mul_lt_mul_of_pos_left
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hab hr) main) hd
  linarith only [key]

theorem vector_source_injective (hm : 0 < m) : Function.Injective (@vectorSource m) := by
  intro x y h
  unfold vectorSource chartNull at h
  have hn : slope m ≠ 0 := by unfold slope; positivity
  have t := smul_right_injective _ hn (add_left_cancel (add_right_cancel h))
  funext i
  have p := congrArg (fun A : Space (m+1) => A i.succ 0) t
  have zero (u : Fin m → ℂ) : columnEncode u 0 i.succ = 0 := by simp [columnEncode]
  simpa only [Matrix.add_apply, columnEncode_succ, Matrix.conjTranspose_apply, zero,
    star_zero,add_zero] using p

theorem vector_label_injective (hm : 0 < m) : Function.Injective (fun v : Fin m → ℂ => chartAlt (firstCorner m) (columnEncode v)) := by
  intro x y h
  unfold chartAlt at h
  have hn : slope m / 2 ≠ 0 := by unfold slope; positivity
  have t := smul_right_injective _ hn (add_left_cancel (add_right_cancel h))
  funext i
  have p := congrArg (fun A : Space (m+1) => A i.succ 0) t
  have zero (u : Fin m → ℂ) : columnEncode u 0 i.succ = 0 := by simp [columnEncode]
  simpa only [Matrix.add_apply, columnEncode_succ, Matrix.conjTranspose_apply, zero,
    star_zero,add_zero] using p

theorem global_normalization (hm : 0 < m) (ne : V.Nonempty) (ck : IsCompact V) :
    ∃ f : (Fin m → ℂ) → (Fin m → ℂ), Continuous f ∧ Function.Injective f ∧
      (∀ w, ∑ i, ‖f w i‖^2 ≤ 1) ∧
      (∀ U ⊆ V, ∀ w, f w ∈ vectorHull (f '' U) ↔ w ∈ vectorHull U) := by
  obtain ⟨z,hz,h⟩ := ck.exists_isMaxOn ne continuous_norm.continuousOn
  let R := ‖z‖ + 1
  have hz0 := norm_nonneg z
  have hp : 0 < R := by unfold R; linarith
  have hM : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 : 0 < (m:ℝ) := by linarith
  let c : ℝ := 1 / ((m:ℝ) * (R + R))
  have hc : 0 < c := by unfold c; positivity
  let f : (Fin m → ℂ) → (Fin m → ℂ) :=
    fun x => (1 / ((m:ℝ) * (R + max R ‖x‖))) • x
  have pos (x : Fin m → ℂ) : 0 < R + max R ‖x‖ := add_pos hp (hp.trans_le (le_max_left _ _))
  have eq (x) (hx : ‖x‖ ≤ R) : f x = c • x := by simp only [f,c,max_eq_left hx]
  have inner (x) (hx : x ∈ V) : ‖x‖ ≤ ‖z‖ := h hx
  have eqv (U) (hU : U ⊆ V) : f '' U = (fun v => c • v) '' U :=
    image_congr (fun x hx => eq x (by have := inner x (hU hx); unfold R; linarith))
  have calcN (x) : ‖f x‖ = ‖x‖ / ((m:ℝ) * (R + max R ‖x‖)) := by
    have := pos x
    rw [show f x = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  refine ⟨f,?_,?_,?_,?_⟩
  · exact (continuous_const.div (continuous_const.mul (continuous_const.add (continuous_const.max continuous_norm)))
      (fun x => (mul_pos h0 (pos x)).ne')).smul continuous_id
  · intro x y e
    have normE := congrArg norm e
    rw [calcN,calcN] at normE
    have k := (strict_radius h0 hp).injective normE
    unfold f at e
    rw [k] at e
    exact smul_right_injective _ (one_div_ne_zero (mul_pos h0 (pos y)).ne') e
  · intro x
    have hn : ‖f x‖ ≤ 1 / (m:ℝ) := by
      rw [calcN,div_le_div_iff₀ (mul_pos h0 (pos x)) h0,one_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_max_right R _).trans (le_add_of_nonneg_left hp.le)) h0.le
    have h1 : 1 / (m:ℝ) ≤ 1 := (div_le_one h0).mpr hM
    calc
      _ ≤ ∑ _ : Fin m, (1 / (m:ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        have hh := (norm_le_pi_norm (f x) i).trans hn
        exact (pow_le_of_le_one (norm_nonneg _) (hh.trans h1) (by decide : (2:ℕ) ≠ 0)).trans hh
      _ = 1 := by simp [nsmul_eq_mul,h0.ne']
  · intro U su x
    rw [eqv U su,← hull_radial (w := x) hc]
    by_cases hx : ‖x‖ ≤ R
    · rw [eq x hx]
    have high : ‖z‖ < R := by unfold R; linarith
    have large : R < ‖x‖ := lt_of_not_ge hx
    have bound : ∀ y ∈ (fun v => c • v) '' U, ‖y‖ ≤ c * ‖z‖ := by
      rintro _ ⟨v,hv,rfl⟩
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (inner _ (su hv)) hc.le
    have pull := fun {y} (hy : y ∈ vectorHull ((fun v => c • v) '' U)) =>
      hull_radius (mul_nonneg hc.le hz0) bound hy
    constructor
    · intro hy
      have bad := pull hy
      rw [calcN] at bad
      have hn := strict_radius h0 hp (high.trans large)
      dsimp only at hn
      rw [max_eq_left high.le] at hn
      apply False.elim
      apply hn.not_ge
      refine bad.trans_eq ?_
      unfold c
      ring
    · intro hy
      have bad := pull hy
      rw [norm_smul,Real.norm_of_nonneg hc.le] at bad
      exact False.elim ((mul_lt_mul_of_pos_left (high.trans large) hc).not_ge bad)

theorem compact_readback (hm : 0 < m) (ne : V.Nonempty) (ck : IsCompact V) :
    ∃ g j : (Fin m → ℂ) → Space (m+1),
      Continuous g ∧ Function.Injective g ∧ Continuous j ∧ Function.Injective j ∧
      (∀ w, g w ∈ flatStates (m+1) ∧ IsUnit (g w) ∧ slope m • (1 : Space (m+1)) ≤ g w) ∧
      ∀ U ⊆ V, U.Nonempty → IsCompact U →
        StateFamily (j '' U) ∧ IsCompact (j '' U) ∧
        (∀ B ∈ j '' U, IsUnit B ∧ (slope m / 2) • (1 : Space (m+1)) ≤ B) ∧
        ∀ w, ((1/2:ℝ) • g w ∈ bareRegion (j '' U) ↔ w ∈ vectorHull U) ∧
          ∀ r : ℝ, Real.log 4 ≤ r →
            strongRate {g w} (j '' U) r ≤ r - Real.log 2 ∧
            (strongRate {g w} (j '' U) r = r - Real.log 2 ↔ w ∈ vectorHull U) := by
  obtain ⟨f,hf,hi,hb,he⟩ := global_normalization hm ne ck
  let j := fun w => chartAlt (firstCorner m) (columnEncode (f w))
  have col := (columnEncode_continuous m).comp hf
  refine ⟨fun w => vectorSource (f w),j,?_,(vector_source_injective hm).comp hi,
    ?_,(vector_label_injective hm).comp hi,fun w => vector_source_full hm (hb w),?_⟩
  · unfold vectorSource chartNull
    exact (continuous_const.add ((continuous_const (y := slope m)).smul (col.add col.star))).add continuous_const
  · unfold j chartAlt
    exact (continuous_const.add ((continuous_const (y := slope m / 2)).smul (col.add col.star))).add continuous_const
  · intro U su nu cu
    have e : j '' U = vectorStates (f '' U) := by
      unfold vectorStates
      rw [image_image,image_image]
    rw [e]
    have sub : ∀ z ∈ f '' U, ∑ i, ‖z i‖^2 ≤ 1 := by rintro _ ⟨z,_,rfl⟩; exact hb z
    obtain ⟨a,b,d⟩ := vector_states_full hm (nu.image f) (cu.image hf) sub
    refine ⟨a,b,d,?_⟩
    intro w
    have key := fun {r : ℝ} (hr : Real.log 4 ≤ r) =>
        vector_readback hm (nu.image f) (cu.image hf) sub (hb w) hr
    exact ⟨(key le_rfl).2.2.trans (he U su w),fun _ hr =>
      ⟨(key hr).1,(key hr).2.1.trans (he U su w)⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.vector_label_injective
#print axioms QuantumSpectral.vector_source_injective
#print axioms QuantumSpectral.strict_radius
#print axioms QuantumSpectral.eval_radial
#print axioms QuantumSpectral.hull_radial
#print axioms QuantumSpectral.hull_radius
#print axioms QuantumSpectral.global_normalization
#print axioms QuantumSpectral.compact_readback

/-! Scalar interpolation for all types at one fixed block length. -/
noncomputable section
namespace QuantumSpectral
open Set
variable {I : Type} [Fintype I]

def typeValue (p x : I → ℝ) : ℝ := ∑ i, p i * (x i - Real.log (p i))

theorem log_tangent_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u * (Real.log v - Real.log u) ≤ v - u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero]; exact hv.le
  have a := Real.log_le_sub_one_of_pos (div_pos hv h)
  rw [Real.log_div hv.ne' h.ne'] at a
  exact (mul_le_mul_of_nonneg_left a h.le).trans_eq (by field_simp)

theorem type_blend {p q : I → ℝ} (hp : Prior p) (hq : Prior q) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (x : I → ℝ) :
    let t := fun i => a*p i + b*q i
    Prior t ∧ a * typeValue p x + b * typeValue q x ≤ typeValue t x ∧
      ∀ y, typeValue t x - typeValue t y =
        a * (typeValue p x - typeValue p y) + b * (typeValue q x - typeValue q y) := by
  intro t
  refine ⟨⟨fun i => add_nonneg (mul_nonneg ha.le (hp.1 i)) (mul_nonneg hb.le (hq.1 i)),?_⟩,?_,?_⟩
  · simp only [t,Finset.sum_add_distrib,← Finset.mul_sum,hp.2,hq.2,mul_one,hab]
  · unfold typeValue
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have pi := hp.1 i
    have qi := hq.1 i
    by_cases h : p i = 0 ∧ q i = 0
    · simp [t,h.1,h.2]
    have ti : 0 < t i := by
      rcases pi.eq_or_lt with e|e
      · have d := qi.lt_of_ne (fun f => h ⟨e.symm,f.symm⟩)
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le pi) (mul_pos hb d)
      exact add_pos_of_pos_of_nonneg (mul_pos ha e) (mul_nonneg hb.le qi)
    have l := mul_le_mul_of_nonneg_left (log_tangent_zero pi ti) ha.le
    have r := mul_le_mul_of_nonneg_left (log_tangent_zero qi ti) hb.le
    have s := congrArg (fun z => z * t i) hab
    dsimp only [t] at l r s ⊢
    linarith only [l,r,s]
  · intro y
    unfold typeValue
    simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold t
    ring

theorem type_parameter (x y : I → ℝ)
    (all : ∀ p, Prior p → typeValue p x ≤ max 0 (typeValue p y)) :
    ∃ h ∈ Icc (0:ℝ) 1, ∀ p, Prior p → typeValue p x ≤ h * typeValue p y := by
  let L := insert 0 {z : ℝ | ∃ p, Prior p ∧ 0 < typeValue p y ∧ z = typeValue p x / typeValue p y}
  have ne : L.Nonempty := ⟨0,Or.inl rfl⟩
  have top : ∀ z ∈ L, z ≤ 1 := by
    rintro _ (e|⟨p,hp,py,rfl⟩)
    · exact e.le.trans zero_le_one
    apply (div_le_iff₀ py).mpr
    rw [one_mul]
    simpa only [max_eq_right py.le] using all p hp
  refine ⟨sSup L,⟨le_csSup ⟨1,top⟩ (show (0:ℝ) ∈ L from Or.inl rfl),csSup_le ne top⟩,?_⟩
  intro q hq
  rcases lt_trichotomy 0 (typeValue q y) with pos|e|neg
  · exact (div_le_iff₀ pos).mp (le_csSup ⟨1,top⟩ (show _ ∈ L from Or.inr ⟨q,hq,pos,rfl⟩))
  · simpa only [← e,max_self,mul_zero] using all q hq
  apply (le_div_iff_of_neg neg).mp
  apply csSup_le ne
  rintro _ (e|⟨p,hp,py,rfl⟩)
  · rw [e,le_div_iff_of_neg neg,zero_mul]
    simpa only [max_eq_left neg.le] using all q hq
  let D := typeValue p y - typeValue q y
  have d : 0 < D := sub_pos.mpr (neg.trans py)
  let a := -typeValue q y / D
  let b := typeValue p y / D
  have ha : 0 < a := div_pos (neg_pos.mpr neg) d
  have hb : 0 < b := div_pos py d
  have hab : a + b = 1 := by unfold a b; rw [← add_div]; exact (div_eq_one_iff_eq d.ne').mpr (by unfold D; ring)
  obtain ⟨pr,lo,eq⟩ := type_blend hp hq ha hb hab x
  have cancel : a * typeValue p y + b * typeValue q y = 0 := by unfold a b; ring
  have bd : a * typeValue p x + b * typeValue q x ≤ 0 := by
    rcases le_max_iff.mp (all _ pr) with left|right
    · exact lo.trans left
    · linarith only [right,eq y,cancel]
  unfold a b at bd
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ d,zero_mul] at bd
  rw [div_le_iff₀ py,div_mul_eq_mul_div,le_div_iff_of_neg neg]
  linarith only [bd]

theorem type_gibbs (v : I → ℝ) :
    (∀ p, Prior p → typeValue p v ≤ 0) ↔ ∑ i, Real.exp (v i) ≤ 1 := by
  constructor
  · intro h
    by_contra! big
    let Z := ∑ i, Real.exp (v i)
    have z : 1 < Z := big
    have zp : 0 < Z := zero_lt_one.trans z
    let p := fun i => Real.exp (v i) / Z
    have hp : Prior p := by
      refine ⟨fun i => (div_pos (Real.exp_pos _) zp).le,?_⟩
      unfold p
      rw [← Finset.sum_div]
      exact div_self zp.ne'
    have hit : typeValue p v = Real.log Z := by
      calc
        _ = ∑ i, p i * Real.log Z := by
          apply Finset.sum_congr rfl
          intro i _
          have ee : Real.log (p i) = v i - Real.log Z := by
            unfold p
            rw [Real.log_div (Real.exp_pos _).ne' zp.ne',Real.log_exp]
          rw [ee]; ring
        _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
    exact (Real.log_pos z).not_ge (hit ▸ h p hp)
  · intro h p hp
    calc
      _ ≤ ∑ i, (Real.exp (v i) - p i) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.log_exp] using log_tangent_zero (hp.1 i) (Real.exp_pos (v i))
      _ ≤ 0 := by rw [Finset.sum_sub_distrib,hp.2]; exact sub_nonpos.mpr h

theorem type_end (x y : I → ℝ) :
    (∀ p, Prior p → typeValue p x ≤ typeValue p y) ↔ ∀ i, x i ≤ y i := by
  classical
  constructor
  · intro h i
    let p := fun j => if j = i then (1:ℝ) else 0
    have hp : Prior p := by
      refine ⟨fun j => ?_,by simp [p]⟩
      dsimp only [p]; split <;> norm_num
    simpa [typeValue,p,ite_mul] using h p hp
  · intro h p hp
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (h i) le_rfl) (hp.1 i)

theorem type_inner (x y : I → ℝ) {h : ℝ} (hh : h < 1) :
    (∀ p, Prior p → typeValue p x ≤ h * typeValue p y) ↔
      ∑ i, Real.exp ((x i - h * y i) / (1 - h)) ≤ 1 := by
  let v := fun i => (x i - h * y i) / (1 - h)
  have pos := sub_pos.mpr hh
  refine Iff.trans ?_ (type_gibbs v)
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  have e : typeValue p x - h * typeValue p y = (1-h) * typeValue p v := by
    unfold typeValue
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    field_simp
    ring
  rw [← sub_nonpos,e]
  exact ⟨fun k => le_of_not_gt (fun d => (mul_pos pos d).not_ge k),mul_nonpos_of_nonneg_of_nonpos pos.le⟩

theorem type_all_iff (x y : I → ℝ) :
    (∀ p, Prior p → typeValue p x ≤ max 0 (typeValue p y)) ↔
      (∀ i, x i ≤ y i) ∨ ∃ h ∈ Ico (0:ℝ) 1,
        ∑ i, Real.exp ((x i - h * y i) / (1 - h)) ≤ 1 := by
  constructor
  · intro h
    obtain ⟨t,⟨l,r⟩,ht⟩ := type_parameter x y h
    rcases r.eq_or_lt with e|e
    · subst t
      exact Or.inl ((type_end x y).mp (by simpa only [one_mul] using ht))
    exact Or.inr ⟨t,⟨l,e⟩,(type_inner x y e).mp ht⟩
  · rintro (he|⟨t,⟨hl,hr⟩,ht⟩) p hp
    · exact ((type_end x y).mpr he p hp).trans (le_max_right _ _)
    refine ((type_inner x y hr).mpr ht p hp).trans ?_
    rcases le_total (typeValue p y) 0 with a|a
    · exact (mul_nonpos_of_nonneg_of_nonpos hl a).trans (le_max_left _ _)
    exact (mul_le_of_le_one_left a hr.le).trans (le_max_right _ _)

theorem type_power_iff (x y : I → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    (∀ p, Prior p → typeValue p (Real.log ∘ x) ≤ max 0 (typeValue p (Real.log ∘ y))) ↔
      (∀ i, x i ≤ y i) ∨ ∃ h ∈ Ico (0:ℝ) 1,
        ∑ i, (x i / (y i ^ h)) ^ ((1:ℝ) / (1 - h)) ≤ 1 := by
  rw [type_all_iff]
  apply or_congr
  · exact forall_congr' fun i => Real.log_le_log_iff (hx i) (hy i)
  · apply exists_congr
    intro h
    apply and_congr_right
    intro _
    have e (i : I) : Real.exp ((Real.log (x i) - h * Real.log (y i)) / (1-h)) =
        (x i / (y i ^ h)) ^ ((1:ℝ) / (1 - h)) := by
      have a := Real.rpow_pos_of_pos (hy i) h
      rw [Real.rpow_def_of_pos (div_pos (hx i) a),Real.log_div (hx i).ne' a.ne',
        Real.log_rpow (hy i)]
      congr 1
      ring
    simp only [Function.comp_apply,e]

open MeasureTheory Filter
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {E : Set (Space m)} {M B : Space m}

/-- Choose the mass before the length, the tests and the type. -/
theorem common_type_mass (ce : IsCompact E) (pe : ∀ X ∈ E, X.PosSemidef)
    (hb : B ∈ E) (dom : M ∈ bareRegion E) :
    ∃ h ∈ Icc (0:ℝ) 1,
      (∀ n f, Trial m n f → 0 < f M → f B = 0 → h = 0) ∧
      ∀ (J : Type) [Fintype J] (f : J → Space m → ℝ),
      (∀ i, ∃ n, Trial m n (f i)) → (∀ i, 0 < f i M) →
      (∀ X ∈ E, X ≠ B → ∑ i, f i X ≤ 1) →
      ∀ y : J → ℝ, (∀ i, 0 < y i) → (∀ i, f i B ≤ y i) →
      ∀ p : J → ℝ, Prior p →
        typeValue p (fun i => Real.log (f i M)) ≤ h * typeValue p (Real.log ∘ y) := by
  let K := ↥E
  let A : K → Space m := fun x => x.val
  let b : K := ⟨B,hb⟩
  let _ : Nonempty K := ⟨b⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp ce
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  have ka : Continuous A := continuous_subtype_val
  have pa : ∀ x, (A x).PosSemidef := fun x => pe x.val x.property
  obtain ⟨μ,hμ⟩ := (exact_log_dominance ka pa).mp dom.2
  let ν := (μ : Measure K)
  let u := ({b} : Set K).indicator (fun _ => (1:ℝ))
  have ui : Integrable u ν := (integrable_const _).indicator (measurableSet_singleton b)
  refine ⟨∫ z, u z ∂ν,⟨integral_nonneg ?_,?_⟩,?_,?_⟩
  · intro z
    by_cases e : z = b <;> simp [u,e]
  · have k := integral_mono ui (integrable_const (1:ℝ)) (by
      intro z
      by_cases e : z = b <;> simp [u,e])
    simpa using k
  · intro n f hf fm fb
    have r : ExactLog ν (fun z => f (A z) / f M) := hμ _ ⟨n,f,hf,fm,fun _ => rfl⟩
    have eq : u =ᵐ[ν] fun _ => 0 := by
      filter_upwards [r.1] with z hz
      have e : z ≠ b := by
        intro he
        subst z
        change 0 < f B / f M at hz
        rw [fb,zero_div] at hz
        exact lt_irrefl _ hz
      simp [u,e]
    rw [integral_congr_ae eq,integral_zero]
  intro J _ f tr pos cap y py byy p hp
  let r := fun i z => f i (A z) / f i M
  have er (i) : ExactLog ν (r i) := by
    obtain ⟨n,hn⟩ := tr i
    exact hμ _ ⟨n,f i,hn,pos i,fun _ => rfl⟩
  let G := fun i z => p i * Real.log (r i z)
  have gi (i) : Integrable (G i) ν := (er i).2.1.const_mul _
  let L := typeValue p (fun i => Real.log (f i M))
  let R := typeValue p (Real.log ∘ y)
  have ae : ∀ᵐ z ∂ν, ∀ i, 0 < r i z := eventually_all.mpr fun i => (er i).1
  have bnd : (fun z => ∑ i, G i z) ≤ᵐ[ν] (fun z => u z * R - L) := by
    filter_upwards [ae] with z hz
    have pz (i) : 0 < f i (A z) := by
      have hpz := (lt_div_iff₀ (pos i)).mp (hz i)
      rwa [zero_mul] at hpz
    have eq : ∑ i, G i z = typeValue p (fun i => Real.log (f i (A z))) - L := by
      unfold L typeValue
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [G,r]
      rw [Real.log_div (pz i).ne' (pos i).ne']
      ring
    rw [eq]
    refine sub_le_sub ?_ le_rfl
    by_cases e : z = b
    · rw [show u z = 1 by simp [u,e],one_mul]
      exact (type_end _ _).mpr (fun i => Real.log_le_log (pz i) (by rw [e]; exact byy i)) p hp
    · rw [show u z = 0 by simp [u,e],zero_mul]
      apply (type_gibbs _).mpr _ p hp
      simp only [Real.exp_log (pz _)]
      exact cap _ z.property (fun k => e (Subtype.ext k))
  have h0 : 0 ≤ ∫ z, ∑ i, G i z ∂ν := by
    rw [integral_finsetSum _ (fun i _ => gi i)]
    apply Finset.sum_nonneg
    intro i _
    unfold G
    rw [integral_const_mul]
    exact mul_nonneg (hp.1 i) (er i).2.2
  have out := h0.trans (integral_mono_ae (integrable_finsetSum _ (fun i _ => gi i))
    ((ui.mul_const R).sub (integrable_const L)) bnd)
  change 0 ≤ ∫ z, u z * R - L ∂ν at out
  rw [integral_sub (ui.mul_const R) (integrable_const _),integral_mul_const,integral_const,
    probReal_univ,one_smul] at out
  exact sub_nonneg.mp out

/-- No tensor-type limits or changing parameters. Drop zero target coordinates
before applying the result. A vanishing distinguished coordinate forces h=0. -/
theorem common_power_mass (ce : IsCompact E) (pe : ∀ X ∈ E, X.PosSemidef)
    (hb : B ∈ E) (dom : M ∈ bareRegion E) :
    ∃ h ∈ Icc (0:ℝ) 1, ∀ (J : Type) [Fintype J] (f : J → Space m → ℝ),
      (∀ i, ∃ n, Trial m n (f i)) → (∀ i, 0 < f i M) →
      (∀ X ∈ E, X ≠ B → ∑ i, f i X ≤ 1) →
      (h = 0 ∧ ∑ i, f i M ≤ 1) ∨
      (h = 1 ∧ ∀ i, f i M ≤ f i B) ∨
      (0 < h ∧ h < 1 ∧ (∀ i, 0 < f i B) ∧
         ∑ i, (f i M / (f i B ^ h)) ^ ((1:ℝ) / (1 - h)) ≤ 1) := by
  obtain ⟨h,⟨hl,hr⟩,zero,all⟩ := common_type_mass ce pe hb dom
  refine ⟨h,⟨hl,hr⟩,?_⟩
  intro J _ f tr pos cap
  have hh := all J f tr pos cap
  by_cases e : h = 0
  · left
    refine ⟨e,?_⟩
    have v := hh (fun i => max 1 (f i B))
      (fun i => zero_lt_one.trans_le (le_max_left _ _)) (fun i => le_max_right _ _)
    rw [e] at v
    simp only [zero_mul] at v
    have := (type_gibbs _).mp v
    simpa only [Real.exp_log (pos _)] using this
  have bp (i) : 0 < f i B := by
    obtain ⟨n,hf⟩ := tr i
    exact (hf.nonneg (pe _ hb)).lt_of_ne (fun w => e (zero n _ hf (pos i) w.symm))
  have v := hh (fun i => f i B) bp (fun _ => le_rfl)
  right
  rcases hr.eq_or_lt with a|a
  · left
    refine ⟨a,?_⟩
    rw [a] at v
    simp only [one_mul] at v
    exact fun i => (Real.log_le_log_iff (pos i) (bp i)).mp ((type_end _ _).mp v i)
  right
  refine ⟨hl.lt_of_ne (Ne.symm e),a,bp,?_⟩
  have s := (type_inner _ _ a).mp v
  have t (i) : Real.exp ((Real.log (f i M) - h * Real.log (f i B)) / (1-h)) =
        (f i M / (f i B ^ h)) ^ ((1:ℝ) / (1 - h)) := by
    have u := Real.rpow_pos_of_pos (bp i) h
    rw [Real.rpow_def_of_pos (div_pos (pos i) u),Real.log_div (pos i).ne' u.ne',
      Real.log_rpow (bp i)]
    congr 1
    ring
  simpa only [Function.comp_apply,t] using s

/-- A single exponent valid even for lists of tests of different lengths. -/
def uniformPower (E : Set (Space m)) (B M : Space m) (h : ℝ) : Prop :=
    ∀ (J : Type) [Fintype J] (f : J → Space m → ℝ),
      (∀ i, ∃ n, Trial m n (f i)) → (∀ i, 0 < f i M) →
      (∀ X ∈ E, X ≠ B → ∑ i, f i X ≤ 1) →
      (h = 0 ∧ ∑ i, f i M ≤ 1) ∨
      (h = 1 ∧ ∀ i, f i M ≤ f i B) ∨
      (0 < h ∧ h < 1 ∧ (∀ i, 0 < f i B) ∧
         ∑ i, (f i M / (f i B ^ h)) ^ ((1:ℝ) / (1 - h)) ≤ 1)

/-- An exact criterion for any compact positive family and any one marked member. -/
theorem marked_power_iff (ce : IsCompact E) (pe : ∀ X ∈ E, X.PosSemidef)
    (hb : B ∈ E) (pm : M.PosSemidef) :
    M ∈ bareRegion E ↔ ∃ h ∈ Icc (0:ℝ) 1, uniformPower E B M h := by
  refine ⟨fun dom => common_power_mass ce pe hb dom,?_⟩
  rintro ⟨h,_,power⟩
  refine ⟨pm,?_⟩
  intro n f hf
  have cont : ContinuousOn f E := continuousOn_iff_continuous_domRestrict.mpr
    (hf.continuous continuous_subtype_val (fun X : ↥E => pe _ X.property))
  obtain ⟨Z,hZ,maxi⟩ := ce.exists_isMaxOn ⟨B,hb⟩ cont
  refine ⟨⟨Z,hZ⟩,?_⟩
  change f M ≤ f Z
  by_contra! gt
  obtain ⟨t,low,high⟩ := exists_between gt
  have tp := (hf.nonneg (pe Z hZ)).trans_lt low
  let g := fun _ : Fin 1 => fun X => t⁻¹ * f X
  have hi : 1 < t⁻¹ * f M := by rw [inv_mul_eq_div]; exact (one_lt_div tp).mpr high
  have lo (X) (hx : X ∈ E) : t⁻¹ * f X ≤ 1 := by
    rw [inv_mul_eq_div]
    exact (div_le_one tp).mpr ((maxi hx).trans low.le)
  have w := power (Fin 1) g (fun _ => ⟨n,hf.multiply (inv_pos.mpr tp).le⟩)
    (fun _ => zero_lt_one.trans hi) (fun X hx _ => by simpa [g] using lo X hx)
  simp only [g,Finset.univ_unique,Finset.sum_singleton] at w
  rcases w with ⟨_,k⟩ | ⟨_,k⟩ | ⟨hl,hr,bp,k⟩
  · exact hi.not_ge k
  · exact hi.not_ge ((k 0).trans (lo _ hb))
  · have v := Real.rpow_le_one (bp 0).le (lo _ hb) hl.le
    exact (Real.one_lt_rpow ((one_lt_div (Real.rpow_pos_of_pos (bp 0) h)).mpr (v.trans_lt hi))
      (one_div_pos.mpr (sub_pos.mpr hr))).not_ge k

theorem power_one_endpoint (ce : IsCompact E) (pe : ∀ X ∈ E, X.PosSemidef)
    (hb : B ∈ E) (pm : M.PosSemidef) (power : uniformPower E B M 1) :
    M ∈ bareRegion {B} := by
  refine ⟨pm,?_⟩
  intro n f hf
  refine ⟨⟨B,rfl⟩,?_⟩
  change f M ≤ f B
  by_contra! gt
  have cont : ContinuousOn f E := continuousOn_iff_continuous_domRestrict.mpr
    (hf.continuous continuous_subtype_val (fun X : ↥E => pe _ X.property))
  obtain ⟨Z,hZ,maxi⟩ := ce.exists_isMaxOn ⟨B,hb⟩ cont
  let t := f Z + 1
  have tp : 0 < t := add_pos_of_nonneg_of_pos (hf.nonneg (pe Z hZ)) zero_lt_one
  have mp := (hf.nonneg (pe B hb)).trans_lt gt
  let g := fun _ : Fin 1 => fun X => t⁻¹ * f X
  have lo (X) (hx : X ∈ E) : t⁻¹ * f X ≤ 1 := by
    rw [inv_mul_eq_div]
    exact (div_le_one tp).mpr ((maxi hx).trans (le_add_of_nonneg_right zero_le_one))
  have w := power (Fin 1) g (fun _ => ⟨n,hf.multiply (inv_pos.mpr tp).le⟩)
    (fun _ => mul_pos (inv_pos.mpr tp) mp) (fun X hx _ => by simpa [g] using lo X hx)
  rcases w with ⟨e,_⟩ | ⟨_,k⟩ | ⟨_,lt,_⟩
  · exact one_ne_zero e
  · exact (mul_lt_mul_of_pos_left gt (inv_pos.mpr tp)).not_ge (k 0)
  · exact lt_irrefl _ lt

theorem single_power_interior (pb : B.PosSemidef) (dom : M ∈ bareRegion (flatStates m ∪ {B}))
    (ht : 1 < M.trace.re) (off : M ∉ bareRegion {B}) :
    ∃ h ∈ Ioo (0:ℝ) 1, ∀ (J : Type) [Fintype J] (f : J → Space m → ℝ),
      (∀ i, ∃ n, Trial m n (f i)) → (∀ i, 0 < f i M) →
      (∀ X ∈ flatStates m, ∑ i, f i X ≤ 1) →
      (∀ i, 0 < f i B) ∧ ∑ i, (f i M / (f i B ^ h)) ^ ((1:ℝ) / (1 - h)) ≤ 1 := by
  have cf : IsCompact (flatStates m) := by
    rcases (flatStates m).eq_empty_or_nonempty with emp|ne
    · rw [emp]; exact isCompact_empty
    have hd : StateFamily (flatStates m) := ⟨ne,fun _ h => h⟩
    have e : closure (flatStates m) = flatStates m :=
      Subset.antisymm (fun Y h => hd.closed_family.2 Y h) subset_closure
    exact e ▸ hd.compact_closure
  let E := flatStates m ∪ {B}
  have ce : IsCompact E := cf.union isCompact_singleton
  have pe : ∀ X ∈ E, X.PosSemidef := by
    rintro X (hx|rfl)
    · exact hx.1
    · exact pb
  have hb : B ∈ E := Or.inr rfl
  obtain ⟨h,⟨l,r⟩,pow⟩ := (marked_power_iff ce pe hb dom.1).mp dom
  have hi := r.lt_of_ne (fun e => off (power_one_endpoint ce pe hb dom.1 (e ▸ pow)))
  have lo : 0 < h := by
    let g := fun _ : Fin 1 => fun Z : Space m => Z.trace.re ^ (1:ℕ)
    have w := pow (Fin 1) g (fun _ => ⟨1,trial_trace _ _⟩)
      (fun _ => by simpa only [g,pow_one] using zero_lt_one.trans ht)
      (by
        rintro X (hX|rfl) hn
        · simp [g,hX.2]
        · exact (hn rfl).elim)
    rcases w with ⟨_,k⟩ | ⟨e,_⟩ | ⟨a,_⟩
    · exact (ht.not_ge (by simpa [g] using k)).elim
    · exact (hi.ne e).elim
    · exact a
  refine ⟨h,⟨lo,hi⟩,?_⟩
  intro J _ f tr pm cap
  have w := pow J f tr pm (by
    rintro X (hX|rfl) hn
    · exact cap X hX
    · exact (hn rfl).elim)
  rcases w with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,_,a⟩
  · exact (lo.ne' e).elim
  · exact (hi.ne e).elim
  · exact a

end QuantumSpectral

#print axioms QuantumSpectral.typeValue
#print axioms QuantumSpectral.log_tangent_zero
#print axioms QuantumSpectral.type_blend
#print axioms QuantumSpectral.type_parameter
#print axioms QuantumSpectral.type_gibbs
#print axioms QuantumSpectral.type_end
#print axioms QuantumSpectral.type_inner
#print axioms QuantumSpectral.type_all_iff
#print axioms QuantumSpectral.type_power_iff
#print axioms QuantumSpectral.common_type_mass
#print axioms QuantumSpectral.common_power_mass
#print axioms QuantumSpectral.uniformPower
#print axioms QuantumSpectral.marked_power_iff
#print axioms QuantumSpectral.power_one_endpoint
#print axioms QuantumSpectral.single_power_interior
