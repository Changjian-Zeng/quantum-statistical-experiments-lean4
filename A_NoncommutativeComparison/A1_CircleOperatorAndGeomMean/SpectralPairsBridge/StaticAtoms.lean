import FiniteTest
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {I : Type}

theorem GeometricSum.sum (s : Finset I) (f : I → ℕ → ℂ) (h : ∀ i, GeometricSum (f i)) :
    GeometricSum (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GeometricSum.const 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem GeometricSum.prod (s : Finset I) (f : I → ℕ → ℂ) (h : ∀ i, GeometricSum (f i)) :
    GeometricSum (fun j => ∏ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GeometricSum.const 1
  | @insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih

variable {m d n k : ℕ} {A B : Mat m} {C D : Mat d} {X Z : Mat n} {Y : Mat k}
  {b : Fin n → ℝ} {c y : Fin k → ℝ}

theorem pencil_eval (hb : ∀ i, 0 < b i) (X : Mat n) (t : ℂ) :
    GeometricSum (fun j => Polynomial.eval t (twist X (fun i => (b i : ℂ)) j).charpoly) := by
  simp only [eval_charpoly, det_apply', Matrix.sub_apply, twist, diagonal_mul]
  apply GeometricSum.sum
  intro σ
  apply GeometricSum.mul (.const _)
  apply GeometricSum.prod
  intro i
  exact (GeometricSum.const _).sub ((GeometricSum.power (hb _)).mul (.const _))

theorem recurrent_pencil (hb : ∀ i, 0 < b i)
    (e : ∃ᶠ j in atTop, (twist X (fun i => (b i : ℂ)) j).charpoly =
      (twist Z (fun i => (b i : ℂ)) j).charpoly) (j : ℕ) :
    (twist X (fun i => (b i : ℂ)) j).charpoly = (twist Z (fun i => (b i : ℂ)) j).charpoly := by
  apply Polynomial.funext
  intro t
  by_contra h
  have a := ((pencil_eval hb X t).sub (pencil_eval hb Z t)).eventual (j := j) (sub_ne_zero.mpr h)
  obtain ⟨i,u,v⟩ := (e.and_eventually a).exists
  exact v (sub_eq_zero.mpr (congrArg (Polynomial.eval t) u))

theorem static_match (p : Support A B X b) (hn : n ≤ 3) (hc : ∀ i, 0 < c i)
    (h : ∃ᶠ j in atTop, mass b (atoms p j) = mass c y) :
    Both A B (diagReal (c*y)) (diagReal c) := by
  have t : ∃ᶠ j in atTop, mass b (atoms p (j+1)) = mass c y := by
    apply frequently_atTop.mpr
    intro a
    obtain ⟨i,hi,g⟩ := frequently_atTop.mp h (a+1)
    exact ⟨i-1,by omega,by simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using g⟩
  have u : ∃ᶠ j in atTop, ∃ f : Fin n → Fin k, atoms p (j+1) = y ∘ f ∧
      mass b (y ∘ f) = mass c y := by
    refine t.mono fun j hj => ?_
    have r (i : Fin n) : ∃ a, y a = atoms p (j+1) i := by
      apply mass_hit (b := c)
      rw [← hj]
      exact mass_pos p.positive _ _
    choose f hf using r
    have eq : atoms p (j+1) = y ∘ f := funext fun i => (hf i).symm
    exact ⟨f,eq,eq ▸ hj⟩
  obtain ⟨f,hf⟩ := frequently_exists.mp u
  let v := y ∘ f
  let V := diagReal (b*v)
  have hv : V.IsHermitian := by
    unfold IsHermitian V diagReal
    rw [diagonal_conjTranspose]
    apply diagonal_eq_diagonal_iff.mpr
    intro i
    simp
  have he : ∃ᶠ j in atTop, (twist X (fun i => (b i : ℂ)) j).charpoly =
      (twist V (fun i => (b i : ℂ)) j).charpoly := by
    refine hf.mono fun j hj => ?_
    have a := atoms_factor p j
    rw [hj.1] at a
    refine a.trans ?_
    unfold rootPoly V twist diagReal
    rw [diagonal_mul_diagonal, charpoly_diagonal]
    apply Finset.prod_congr rfl
    intro i _
    simp only [v, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_pow, pow_succ, mul_assoc]
  obtain ⟨_,_,g⟩ := hf.exists
  exact p.both.symm.trans ((small_pencil (N := 0) hn p.faithful.isHermitian hv
    (fun i => Complex.ofReal_ne_zero.mpr (p.positive i).ne')
    (fun j _ _ => recurrent_pencil p.positive he j)).trans (both_likelihood p.positive hc g))

theorem static_both (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3) (hk : k ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (hstatic : ∃ᶠ j in atTop, mass c (atoms q j) = mass c y)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) : Both A B C D := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  have t := hstatic.and_eventually (recover_atoms p q hp hq E ha hz e)
  exact (static_match p hn q.positive (t.mono fun _ ht => ht.2.trans ht.1)).trans
    (static_match q hk q.positive hstatic).symm

theorem mixed_interval (p : Support A B X b) (q : Support C D (diagReal (c*y)) c) (hn : n ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hy : ∀ i, 0 < y i)
    (E : Expansion (fun j u => moment b (atoms p j) u - moment c y u))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    Both A B C D := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr hz
  have ee : Set.EqOn (curve p) (moment c y) (Set.Ioo a z) :=
    fun _ ht => (e ht).trans (diagonal_curve q hy (ha.trans_lt ht.1))
  have eq := hp.eqOn_of_preconnected_of_eventuallyEq
    (fun r _ => analytic_moment c y r (Set.mem_univ _)) isPreconnected_Ioi
    (show u ∈ Set.Ioi 0 from ha.trans_lt hu.1) (ee.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu))
  have zero : ∀ᶠ j : ℕ in atTop, moment b (atoms p j) (j : ℝ)⁻¹ - moment c y (j : ℝ)⁻¹ = 0 := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [← curve_at p hj, sub_eq_zero]
    exact eq (show 0 < (j : ℝ)⁻¹ by positivity)
  apply Both.trans _ q.both
  apply static_match p hn q.positive
  apply Eventually.frequently
  filter_upwards [separate E zero] with j hj
  apply mass_of_interval (atoms_pos p j) hy (show (-1 : ℝ) < 1 by norm_num)
  exact fun t ht => sub_eq_zero.mp (hj t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))

end SpectralPairs
