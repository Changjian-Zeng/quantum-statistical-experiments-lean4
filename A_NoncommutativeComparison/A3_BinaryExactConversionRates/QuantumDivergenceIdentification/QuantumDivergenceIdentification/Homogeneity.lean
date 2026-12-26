import QuantumDivergenceIdentification.SectorIdentification

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set NestTensor
set_option maxHeartbeats 900000

/-- Positive additivity on the open ray needs no boundary value or regularity assumption. -/
theorem positive_linear (f : ℝ → ℝ) (p : ∀ t, 0 < t → 0 < f t)
    (a : ∀ t s, 0 < t → 0 < s → f (t+s) = f t + f s) (t : ℝ) (ht : 0 < t) :
    f t = t * f 1 := by
  have mono : StrictMonoOn f (Ioi 0) := by
    intro x hx y _ h
    have z := a x (y-x) hx (sub_pos.mpr h)
    rw [add_sub_cancel] at z
    exact z.symm ▸ lt_add_of_pos_right _ (p _ (sub_pos.mpr h))
  have nat (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
      f (n*x) = n*f x := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.cast_succ,add_mul,one_mul,a _ _ (by positivity) hx,ih,add_mul,one_mul]
  have h := p 1 one_pos
  apply (div_eq_iff h.ne').mp
  apply eq_of_forall_lt_rat_iff_lt
  intro r
  by_cases hr : 0 < (r : ℝ)
  · have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
    rw [Rat.cast_def] at hr ⊢
    have hm := (lt_div_iff₀ hd).mp hr
    rw [zero_mul] at hm
    have hn : 0 < r.num := by exact_mod_cast hm
    have e : (r.num : ℝ) = (r.num.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hn.le).symm
    have k := mono.lt_iff_lt (show (r.den : ℝ)*t ∈ Ioi (0:ℝ) from mul_pos hd ht)
      (show (r.num.toNat : ℝ)*1 ∈ Ioi (0:ℝ) by rw [mul_one,← e]; exact hm)
    have n : 0 < r.num.toNat := by omega
    rw [nat t ht _ r.den_pos,nat 1 one_pos _ n,mul_one,← e] at k
    rw [lt_div_iff₀ hd,lt_div_iff₀ hd,mul_comm t,div_mul_eq_mul_div,div_lt_iff₀ h,mul_comm (f t)]
    exact k
  · exact iff_of_false (not_lt.mpr ((not_lt.mp hr).trans (div_pos (p _ ht) h).le))
      (not_lt.mpr ((not_lt.mp hr).trans ht.le))

variable {u : Rows} {P : Set (Rows → ℝ)} {q : ℝ → Sector u → ℝ}

structure MassLaw (u : Rows) (q : ℝ → Sector u → ℝ) : Prop where
  pos : ∀ t, 0 < t → ∀ x, 0 < q t x
  repeatFlag : ∀ t, 0 < t → ∀ p ∈ Ioo (0:ℝ) 1, ∀ x, q t (sectorFlag u p x x) = q t x
  sum : ∀ t s, 0 < t → 0 < s → ∀ x y,
    q (t+s) (sectorFlag u (t/(t+s)) x y) = q t x + q s y

theorem mass_linear (a : MassLaw u q) (t : ℝ) (ht : 0 < t) (x : Sector u) :
    q t x = t * q 1 x := by
  apply positive_linear (fun r => q r x) (fun r h => a.pos r h x) _ t ht
  intro r s hr hs
  have z := add_pos hr hs
  have e : r/(r+s) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hr z,(div_lt_one z).mpr (lt_add_of_pos_right _ hs)⟩
  exact (a.repeatFlag _ z _ e x).symm.trans (a.sum r s hr hs x x)

theorem mass_flag (a : MassLaw u q) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (x y : Sector u) :
    q 1 (sectorFlag u p x y) = p * q 1 x + (1-p) * q 1 y := by
  have h := sub_pos.mpr hp.2
  have e := a.sum p (1-p) hp.1 h x y
  rwa [add_sub_cancel,div_one,mass_linear a p hp.1,mass_linear a (1-p) h] at e

theorem mass_ordinary (h : SectorInput u P) {D : Sector u → ℝ} (d : SectorLaw u D)
    (pos : 0 < D (sectorRef u)) {c : ℝ} (hc : c ≠ 0) (a : MassLaw u q)
    (eq : ∀ x, D x = c * Real.log (q 1 x)) :
    normalize (sectorSystem u) D ∈ readingSpace u P := by
  have z : D (sectorBlank u) = 0 := ((sector_law_iff _).mp d).unit
  rw [eq] at z
  have b := Real.exp_log (a.pos 1 one_pos (sectorBlank u))
  rw [(mul_eq_zero.mp z).resolve_left hc,Real.exp_zero] at b
  apply sector_ordinary h d pos hc (a.pos 1 one_pos) eq
  intro x p hp
  have v : p ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num : (0:ℝ) < 1/4) hp.1,
    lt_trans hp.2 (by norm_num : (3:ℝ)/4 < 1)⟩
  rw [mass_flag a p v,← b,mul_one,add_comm]

end QuantumDivergenceIdentification
