import Converse

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace QRate
open Real Filter

theorem arbitrarily_small {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    ∃ h L : ℝ, 0 < h ∧ h < 1/4 ∧ 1 < L ∧ L + 1/L = specTrace h ∧
      ∀ Z : ℝ, 0 ≤ Z → Z ≤ log ((1+h)/(1-h)) →
        0 < target L ∧ source h Z / target L ≤ 12*h ∧ 12*h < min eta 1 ∧
        source h Z / target L * noise h < lam ∧
        ∀ ok : ℕ → ℕ → Prop,
          (Pays ok (source h Z) (target L) (noise h) (fun _ => 0) ∨
           Pays ok (source h Z) (target L) (noise h) (decays lam)) →
          limsup (best ok) atTop ≤ source h Z / target L := by
  obtain ⟨h,hh,hu,hsmall,hgap⟩ := choose_scale hlam (lt_min heta zero_lt_one)
  obtain ⟨L,hL,he⟩ := large_root hh hu.le
  have h1 : 1 < 1/h := (lt_div_iff₀ hh).mpr (by linarith only [hu])
  refine ⟨h,L,hh,hu,h1.trans_le (root_bound hh hu.le hL he),he,?_⟩
  intro Z hz hz'
  obtain ⟨hp,hc⟩ := ratio_cap hh hu.le hL he hz'
  have hn : 0 < noise h := by unfold noise; linarith only [log_floor hh hu.le]
  have hg := (mul_le_mul_of_nonneg_right hc hn.le).trans_lt hgap
  have hs : 0 ≤ source h Z := by
    have ht : 0 ≤ 1-2*h^2 := by nlinarith
    have hl : 0 ≤ log ((1-h^2)/h^2) :=
      log_nonneg ((le_div_iff₀ (pow_pos hh 2)).mpr (by linarith only [ht]))
    exact add_nonneg (mul_nonneg (by linarith only [hu]) hz)
      (mul_nonneg (mul_nonneg hh.le ht) hl)
  refine ⟨hp,hc,hsmall,hg,?_⟩
  rintro ok (pay|pay)
  · exact exact_limsup hs hp pay
  · exact exponential_limsup hs hp hn hg pay

/-- Testing only the original length m=n is insufficient.
    Take X=1, Y=2, L=3, lam=2, E=n and V=3n. -/
theorem full_length_only (n : ℕ) (hn : 0 < n) :
    (1 + excess (decays 2 n) 3 n) * (n*2) ≤
      n*1 + excess (decays 2 n) 3 n * (n*3) ∧
    (1:ℝ)/2 * 3 < 2 ∧ (1:ℝ)/2 < (n:ℝ)/n := by
  have h : 1 ≤ excess (decays 2 n) 3 n := by
    unfold excess decays
    rw [mul_assoc, ← exp_add]
    linarith only [add_one_le_exp (-2*(n:ℝ)+n*3),Nat.cast_nonneg (α := ℝ) n]
  refine ⟨?_,by norm_num,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  · rw [div_self (by positivity : (n:ℝ) ≠ 0)]
    norm_num

variable {ι : Type} [Nonempty ι]

def game (X Y P : ι → ℝ) (i j : ι) : ℝ := (X i + P i - P j) / Y j

theorem middle_lower (X Y P : ι → ℝ)
    (hy : ∀ i, 0 < Y i) (hxy : ∀ i, Y i ≤ X i)
    (hb : BddAbove (Set.range (fun i => X i + P i))) :
    1 ≤ ⨅ j, ⨆ i, game X Y P i j := by
  obtain ⟨b,hb⟩ := hb
  refine le_ciInf fun j => ?_
  have hbd : BddAbove (Set.range (fun i => game X Y P i j)) := by
    refine ⟨(b-P j)/Y j,?_⟩
    rintro _ ⟨i,rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hb ⟨i,rfl⟩) _) (hy j).le
  refine le_trans ?_ (le_ciSup hbd j)
  unfold game
  rw [add_sub_cancel_right]
  exact (one_le_div (hy j)).mpr (hxy j)

theorem inner_eq (X Y P : ι → ℝ)
    (hb : BddBelow (Set.range (fun i => X i + P i))) (j : ι) (hy : 0 < Y j) :
    (⨅ i, game X Y P i j) = ((⨅ i, X i + P i) - P j) / Y j := by
  have hl (i : ι) : ((⨅ l, X l + P l) - P j) / Y j ≤ game X Y P i j :=
    div_le_div_of_nonneg_right (sub_le_sub_right (ciInf_le hb i) _) hy.le
  have hbd : BddBelow (Set.range (fun i => game X Y P i j)) := by
    refine ⟨((⨅ l, X l + P l) - P j) / Y j,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hl i
  refine le_antisymm ((le_div_iff₀ hy).mpr ?_) (le_ciInf hl)
  rw [le_sub_iff_add_le]
  refine le_ciInf fun i => ?_
  exact le_sub_iff_add_le.mp ((le_div_iff₀ hy).mp (ciInf_le hbd i))

theorem positive_lower (X Y P : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hy : ∀ i, c ≤ Y i) (hxy : ∀ i, Y i ≤ X i) (hp : ∀ i, 0 ≤ P i) :
    1 ≤ ⨆ j, ⨅ i, game X Y P i j := by
  let I := ⨅ i, X i + P i
  have hlow (i : ι) : c ≤ X i + P i := (hy i).trans
    ((hxy i).trans (le_add_of_nonneg_right (hp i)))
  have hb : BddBelow (Set.range (fun i => X i + P i)) := by
    refine ⟨c,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hlow i
  have hi : 0 < I := hc.trans_le (le_ciInf hlow)
  have hpos (i : ι) := hc.trans_le (hy i)
  simp_rw [fun j => inner_eq X Y P hb j (hpos j)]
  let f (j : ι) := (I-P j)/Y j
  have hbd : BddAbove (Set.range f) := by
    refine ⟨I/c,?_⟩
    rintro _ ⟨j,rfl⟩
    refine (div_le_div_iff₀ (hpos j) hc).mpr ?_
    exact (mul_le_mul_of_nonneg_right (sub_le_self I (hp j)) hc.le).trans
      (mul_le_mul_of_nonneg_left (hy j) hi.le)
  let M := ⨆ i, f i
  change 1 ≤ M
  by_contra! bad
  have drag : I + (1-M)*c ≤ I := by
    refine le_ciInf fun i => ?_
    have he : I - P i ≤ M*Y i := (div_le_iff₀ (hpos i)).mp (le_ciSup hbd i)
    linarith only [he,hxy i,mul_le_mul_of_nonneg_left (hy i) (sub_nonneg.mpr bad.le)]
  linarith only [drag,mul_pos (sub_pos.mpr bad) hc]

/-- In the negative branch g=t/(t-1), A=-mu. X,Y denote the
    reverse sandwiched divergences at 1-t. No bound away from zero
    on g and no attainment of either infimum are needed. -/
theorem negative_lower (X Y g : ι → ℝ) {c A : ℝ} (hc : 0 < c)
    (hy : ∀ i, c ≤ Y i) (hxy : ∀ i, Y i ≤ X i)
    (hg : ∀ i, 0 < g i) (hg1 : ∀ i, g i ≤ 1) (ha : (⨅ i, X i) ≤ A) :
    1 ≤ ⨆ j, ⨅ i, game (fun t => g t*X t) (fun t => g t*Y t)
      (fun t => -(g t*A)) i j := by
  have hx (i : ι) := (hy i).trans (hxy i)
  have ha0 : 0 < A := hc.trans_le ((le_ciInf hx).trans ha)
  let H (i : ι) := g i*X i + -(g i*A)
  let I := ⨅ i, H i
  have hfloor (i : ι) : -(g i*A) ≤ H i :=
    le_add_of_nonneg_left (mul_nonneg (hg i).le (hc.trans_le (hx i)).le)
  have hb : BddBelow (Set.range H) := by
    refine ⟨-A,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (neg_le_neg (mul_le_of_le_one_left ha0.le (hg1 i))).trans (hfloor i)
  have hi (i : ι) : I ≤ H i := ciInf_le hb i
  have hi0 : I ≤ 0 := by
    by_contra! bad
    have hi' : I+A ≤ ⨅ i, X i := by
      refine le_ciInf fun i => ?_
      have hh : I ≤ g i*(X i - A) := by
        rw [mul_sub,sub_eq_add_neg]
        exact hi i
      have hxa : 0 < X i - A := pos_of_mul_pos_right (bad.trans_le hh) (hg i).le
      exact le_sub_iff_add_le.mp (hh.trans (mul_le_of_le_one_left hxa.le (hg1 i)))
    linarith only [bad,ha,hi']
  have hpos (i : ι) := mul_pos (hg i) (hc.trans_le (hy i))
  simp_rw [fun j => inner_eq (fun t => g t*X t) (fun t => g t*Y t)
    (fun t => -(g t*A)) hb j (hpos j)]
  let f (j : ι) := (I - -(g j*A))/(g j*Y j)
  have hbd : BddAbove (Set.range f) := by
    refine ⟨A/c,?_⟩
    rintro _ ⟨i,rfl⟩
    refine (div_le_div_iff₀ (hpos i) hc).mpr ?_
    linarith only [mul_le_mul_of_nonneg_right hi0 hc.le,
      mul_le_mul_of_nonneg_left (hy i) (mul_pos ha0 (hg i)).le]
  let M := ⨆ i, f i
  change 1 ≤ M
  by_contra! bad
  let d := (1-M)*c
  have hd : 0 < d := mul_pos (sub_pos.mpr bad) hc
  have hdrag (i : ι) : I + g i*d ≤ H i := by
    have he : I - -(g i*A) ≤ M*(g i*Y i) := (div_le_iff₀ (hpos i)).mp (le_ciSup hbd i)
    unfold H d
    linarith only [he,mul_le_mul_of_nonneg_left (hxy i) (hg i).le,
      mul_le_mul_of_nonneg_left (hy i) (mul_pos (hg i) (sub_pos.mpr bad)).le]
  have hi' : (I*A)/(A+d) ≤ I := by
    refine le_ciInf fun i => ?_
    refine (div_le_iff₀ (add_pos ha0 hd)).mpr ?_
    linarith only [mul_le_mul_of_nonneg_right (hdrag i) ha0.le,
      mul_le_mul_of_nonneg_right (hfloor i) hd.le]
  have hin : 0 ≤ I := by
    by_contra! hn
    linarith only [(div_le_iff₀ (add_pos ha0 hd)).mp hi',mul_neg_of_neg_of_pos hn hd]
  have hx' : d+A ≤ ⨅ i, X i := by
    refine le_ciInf fun i => ?_
    refine le_sub_iff_add_le.mp ((mul_le_mul_iff_right₀ (hg i)).mp ?_)
    rw [mul_sub,sub_eq_add_neg]
    exact (le_add_of_nonneg_left hin).trans (hdrag i)
  linarith only [hx',hd,ha]


/-- The middle branch takes a common additive shift P on both
    indices. Its sign convention only enters the upper bound on X+P.
    The two boundary arguments belong to the exterior branches. -/
theorem interval_lower {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ]
    (Xn Yn g : α → ℝ) (Xm Ym : β → ℝ) (P : ℝ → β → ℝ) (Xp Yp u : γ → ℝ)
    {c d a lam : ℝ} (hl : 0 ≤ lam)
    (hc : 0 < c) (hyn : ∀ i, c ≤ Yn i) (hxn : ∀ i, Yn i ≤ Xn i)
    (hg : ∀ i, 0 < g i) (hg1 : ∀ i, g i ≤ 1) (ha : (⨅ i, Xn i) ≤ a)
    (hym : ∀ i, 0 < Ym i) (hxm : ∀ i, Ym i ≤ Xm i)
    (hb : ∀ m : ℝ, -a < m → m < 0 → BddAbove (Set.range (fun i => Xm i + P m i)))
    (hd : 0 < d) (hyp : ∀ i, d ≤ Yp i) (hxp : ∀ i, Yp i ≤ Xp i) (hu : ∀ i, 0 ≤ u i) :
    1 ≤ ⨅ m : Set.Icc (-lam) lam,
      if (m : ℝ) ≤ -a then
        ⨆ j, ⨅ i, game (fun t => g t*Xn t) (fun t => g t*Yn t)
          (fun t => -(g t * -(m:ℝ))) i j
      else if (m : ℝ) < 0 then
        ⨅ j, ⨆ i, game Xm Ym (P m) i j
      else
        ⨆ j, ⨅ i, game Xp Yp (fun t => u t * (m:ℝ)) i j := by
  have : Nonempty (Set.Icc (-lam) lam) := ⟨⟨0,neg_nonpos.mpr hl,hl⟩⟩
  refine le_ciInf fun m => ?_
  split
  next hm => exact negative_lower Xn Yn g hc hyn hxn hg hg1 (ha.trans (by linarith only [hm]))
  next hm =>
    split
    next h0 => exact middle_lower Xm Ym (P m) hym hxm (hb m (not_le.mp hm) h0)
    next h0 =>
      exact positive_lower Xp Yp (fun t => u t * (m:ℝ)) hd hyp hxp
        (fun i => mul_nonneg (hu i) (not_lt.mp h0))

end QRate
#print axioms QRate.arbitrarily_small
#print axioms QRate.full_length_only
#print axioms QRate.game
#print axioms QRate.middle_lower
#print axioms QRate.inner_eq
#print axioms QRate.positive_lower
#print axioms QRate.negative_lower
#print axioms QRate.interval_lower
