import LeadingAtoms
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

variable {X : Mat 3} {b : Fin 3 → ℝ}

def cubicMoment (X : Mat 3) (b : Fin 3 → ℝ) (v : Option Bool → ℝ) :=
  let Z := normalized X b
  let x := leadAtom Z (v (some false)) (v (some true))
  let w := leadPair Z (v (some false)) (v (some true))
  b topRank * Real.exp (v none * Real.log x) +
    b midRank * Real.exp (v none * Real.log (w/x)) +
    b endRank * Real.exp (v none * Real.log (Z.det.re/w))

theorem cubic_analytic (p : Support A B X b) : AnalyticAt ℝ (cubicMoment X b) 0 := by
  have c (i : Option Bool) : AnalyticAt ℝ (fun v : Option Bool → ℝ => v i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Bool => ℝ) i).analyticAt 0
  obtain ⟨f,g,hx,hw,hd⟩ := lead_analytic p (c (some false)) (c (some true)) rfl rfl
  have t {y : (Option Bool → ℝ) → ℝ} (a : ℝ) (h : AnalyticAt ℝ y 0) (e : 0 < y 0) :
      AnalyticAt ℝ (fun v => a * Real.exp (v none * Real.log (y v))) 0 :=
    analyticAt_const.mul ((c none).mul ((analyticAt_log e).comp h)).rexp
  exact ((t (b topRank) f hx).add
    (t (b midRank) (g.div f hx.ne') (div_pos hw hx))).add
    (t (b endRank) ((show AnalyticAt ℝ (fun _ : Option Bool → ℝ =>
      (normalized X b).det.re) 0 from analyticAt_const).div g hw.ne') (div_pos hd hw))

def cubicBases (b : Fin 3 → ℝ) (i : Bool) :=
  if i then b endRank / b midRank else b midRank / b topRank

set_option maxHeartbeats 800000 in
theorem cubic_value (p : Support A B X b) (ht : b midRank < b topRank)
    (hr : b endRank < b midRank) :
    ∀ᶠ j : ℕ in atTop, ∀ u : ℝ,
      cubicMoment X b (fun a => Option.elim a u (fun i => cubicBases b i ^ j)) =
        moment b (atoms p j) u := by
  filter_upwards [lead_exact p ht hr] with j h u
  let Z := normalized X b
  let v := fun a => Option.elim a u (fun i => cubicBases b i ^ j)
  let x := atoms p j topRank
  let y := atoms p j midRank
  let z := atoms p j endRank
  have f : leadAtom Z (v (some false)) (v (some true)) = x := h.1
  have g : leadPair Z (v (some false)) (v (some true)) = x*y := h.2
  have d : Z.det.re = x*y*z := (ranked_forms p j).2.2
  have a : 0 < x := atoms_pos p j _
  have l : 0 < y := atoms_pos p j _
  have e : moment b (atoms p j) u =
      b topRank * Real.exp (u*Real.log x) + b midRank * Real.exp (u*Real.log y) +
      b endRank * Real.exp (u*Real.log z) := by
    rw [moment, ← Equiv.sum_comp (rankIndex 3), Fin.sum_univ_three]
    rfl
  rw [e]
  change cubicMoment X b v = _
  change b topRank * Real.exp (u * Real.log (leadAtom Z (v (some false)) (v (some true)))) +
    b midRank * Real.exp (u * Real.log (leadPair Z (v (some false)) (v (some true)) /
      leadAtom Z (v (some false)) (v (some true)))) +
    b endRank * Real.exp (u * Real.log (Z.det.re / leadPair Z (v (some false)) (v (some true)))) = _
  rw [f,g,d,mul_div_cancel_left₀ _ a.ne',mul_div_cancel_left₀ _ (mul_pos a l).ne']

theorem cubic_germ (p : Support A B X b) (ht : b midRank < b topRank)
    (hr : b endRank < b midRank) :
    ∃ q : Bool → ℝ, (∀ i, 0 < q i ∧ q i < 1) ∧
      ∃ F : (Option Bool → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
        ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, F (fun a => Option.elim a u (fun i => q i ^ j)) =
          moment b (atoms p j) u := by
  refine ⟨cubicBases b,?_,cubicMoment X b,cubic_analytic p,cubic_value p ht hr⟩
  intro i
  cases i
  · exact ⟨div_pos (p.positive midRank) (p.positive topRank),
      (div_lt_one (p.positive topRank)).mpr ht⟩
  · exact ⟨div_pos (p.positive endRank) (p.positive midRank),
      (div_lt_one (p.positive midRank)).mpr hr⟩


theorem ranked_injective (ht : b midRank < b topRank) (hr : b endRank < b midRank) :
    Function.Injective b := by
  intro i j e
  obtain ⟨i,rfl⟩ := (rankIndex 3).surjective i
  obtain ⟨j,rfl⟩ := (rankIndex 3).surjective j
  have tr := hr.trans ht
  unfold topRank midRank at ht
  unfold midRank endRank at hr
  unfold topRank endRank at tr
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (ht.ne e).elim
    | exact (ht.ne' e).elim
    | exact (hr.ne e).elim
    | exact (hr.ne' e).elim
    | exact (tr.ne e).elim
    | exact (tr.ne' e).elim

theorem diagonal_of_strict (p : Support A B X b) (ht : b midRank < b topRank)
    (hr : b endRank < b midRank) (h : Commute X (diagReal b)) :
    ∃ y : Fin 3 → ℝ, (∀ i, 0 < y i) ∧ X = diagReal (b*y) := by
  refine ⟨fun i => (X i i).re / b i, fun i => div_pos
    (Complex.pos_iff.mp p.faithful.diag_pos).1 (p.positive _), ?_⟩
  ext i j
  by_cases e : i = j
  · subst j
    rw [diagReal,diagonal_apply_eq,Pi.mul_apply,mul_div_cancel₀ _ (p.positive i).ne']
    exact Complex.ext rfl (Complex.pos_iff.mp p.faithful.diag_pos).2.symm
  · rw [diagReal, diagonal_apply_ne _ e]
    have m := congrArg (fun Z : Mat 3 => Z i j) h.eq
    simp only [diagReal,mul_diagonal,diagonal_mul] at m
    apply (mul_eq_zero.mp (show X i j * ((b j : ℂ) - (b i : ℂ)) = 0 by
      rw [mul_sub, m, mul_comm, sub_self])).resolve_right
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne ((ranked_injective ht hr).ne (Ne.symm e)))

end SpectralPairs
