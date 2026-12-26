import CenterActive

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {L R : Matrix O O ℂ} {t d p q c : ℝ}

theorem interior_near (p q : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hv : c • (1 : Matrix O O ℂ) ≤ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L R : Matrix O O ℂ,
      L.IsHermitian → R.IsHermitian → ‖L‖ < δ → ‖R‖ < δ → Correctable p q d V L R := by
  let o : Matrix O O ℂ × Matrix O O ℂ := (0,0)
  let f (z : Matrix O O ℂ × Matrix O O ℂ) := increase p q z.1 z.2
  let g (z : Matrix O O ℂ × Matrix O O ℂ) := decrease p q z.1 z.2
  have a : Continuous f := by unfold f increase; fun_prop
  have b : Continuous g := by unfold g decrease; fun_prop
  have x : ‖f o‖ < d*c := by simpa [f,o,increase] using mul_pos hd hc
  have y : ‖g o‖ < d*c := by simpa [g,o,decrease] using mul_pos hd hc
  have u : ∀ᶠ z in 𝓝 o, ‖f z‖ < d*c ∧ ‖g z‖ < d*c :=
    (a.norm.continuousAt.eventually (gt_mem_nhds x)).and
      (b.norm.continuousAt.eventually (gt_mem_nhds y))
  obtain ⟨δ,k,l⟩ := Metric.eventually_nhds_iff.mp u
  have pos (A : Matrix O O ℂ) (ha : A.IsHermitian) (h : ‖A‖ < d*c) : 0 ≤ d • V + A := by
    have w := small_order ha.neg (show ‖-A‖ ≤ d*c by rw [norm_neg]; exact h.le)
    rw [mul_smul] at w
    exact neg_le_iff_add_nonneg.mp (w.trans (smul_le_smul_of_nonneg_left hv hd.le))
  refine ⟨δ,k,?_⟩
  intro L R hl hr z w
  have e := l (y:=(L,R)) (by simpa [Prod.dist_eq,o] using And.intro z w)
  have i : (increase p q L R).IsHermitian :=
    hr.add (((hl.sub hr).smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint]))
  have j : (decrease p q L R).IsHermitian :=
    hr.sub (((hl.sub hr).smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint]))
  exact ⟨pos _ i e.1,pos _ j e.2⟩

omit [DecidableEq O] in
theorem center_hermitian (hu : U.PosSemidef) (hv : V.PosSemidef) :
    (center V U).IsHermitian := by
  have a : U.trace = (U.trace.re : ℂ) := Complex.ext rfl
    (Complex.nonneg_iff.mp hu.trace_nonneg).2.symm
  rw [center,a,real_cast]
  exact hu.isHermitian.sub (hv.isHermitian.smul (by simp [IsSelfAdjoint]))

omit [DecidableEq O] in
theorem mismatch_hermitian {A : Chart K O} (m : K → ℕ) (s : ℝ → ℝ) (h : ℝ)
    (hu : U.PosSemidef) (hv : V.PosSemidef)
    (a : ∀ i, (A.up i t).PosSemidef ∧ (A.down i t).PosSemidef) :
    (mismatch m A U V s h t).IsHermitian := by
  have z : (rowImage m A (s t) h t).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
    · exact smul_nonneg (exp_pos _).le (a i).1.nonneg
    exact smul_nonneg (exp_pos _).le (a i).2.nonneg
  exact (center_hermitian hu hv).sub (center_hermitian z hv)

end FlagSplice
