import AcoModel

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {u v : ℝ}

theorem gain_sq (hu : 0 < u) (hv : 0 < v) :
    gain u v ^ 2 = 8 / normSq u v := by
  have h := normSq_pos hu hv
  exact Real.sq_sqrt (by positivity)

theorem level_floor (hu : u ∈ Set.Icc (1:ℝ) 3) (hv : v ∈ Set.Icc (1:ℝ) 3)
    (i : Site) : 1/45 ≤ level u v i := by
  have g (x : ℝ) (h : x ∈ Set.Icc (1:ℝ) 3) (b : Bool) :
      (if b then x⁻¹ else 1) ∈ Set.Icc (1/3:ℝ) 1 := by
    have p : 0 < x := by linarith [h.1]
    split
    · rw [← one_div]
      exact ⟨one_div_le_one_div_of_le p h.2, (div_le_iff₀ p).mpr (by simpa using h.1)⟩
    · norm_num
  have h (j : Site) : raw u v j ∈ Set.Icc (1/45:ℝ) 1 := by
    have l := g _ hu j.1.1
    have r := g _ hv j.1.2
    have w : height j.2 ∈ Set.Icc (1/5:ℝ) 1 := by unfold height; split <;> norm_num
    constructor
    · calc
        (1/45:ℝ) = 1/3 * (1/3) * (1/5) := by norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul l.1 r.1 (by norm_num) (by linarith [l.1]))
          w.1 (by norm_num) (mul_nonneg (by linarith [l.1]) (by linarith [r.1]))
    · exact (mul_le_of_le_one_left (by linarith [w.1])
        ((mul_le_of_le_one_left (by linarith [r.1]) l.2).trans r.2)).trans w.2
  have le : normSq u v ≤ 8 := by
    calc
      _ ≤ ∑ _j : Site, (1:ℝ) := sum_le_sum fun j _ => pow_le_one₀
        (by linarith [(h j).1]) (h j).2
      _ = _ := by simp
  have ge : 1 ≤ gain u v := by
    have p := normSq_pos (show 0 < u by linarith [hu.1]) (show 0 < v by linarith [hv.1])
    exact Real.one_le_sqrt.mpr (by rwa [le_div_iff₀ p, one_mul])
  exact (h i).1.trans (le_mul_of_one_le_left (by linarith [(h i).1]) ge)

theorem diag_herm {I : Type} [DecidableEq I] (m : I → ℝ) :
    (scaleDiag m)ᴴ = scaleDiag m := by
  ext i j
  by_cases e : i = j <;> simp [scaleDiag,conjTranspose_apply,e,Ne.symm]

theorem sandwich_floor (d : Bool) (m : Site → ℝ) :
    diagonal (fun i => (((m i)^2/16:ℝ):ℂ)) ≤ scaleDiag m * basic d * scaleDiag m := by
  have h := (Matrix.le_iff.mp (basic_floor d)).mul_mul_conjTranspose_same (scaleDiag m)
  rw [diag_herm, mul_sub, sub_mul] at h
  have e : scaleDiag m * diagonal (fun _ : Site => (1/16:ℂ)) * scaleDiag m =
      diagonal (fun i => (((m i)^2/16:ℝ):ℂ)) := by
    ext i j
    simp only [scaleDiag, Matrix.mul_diagonal, diagonal_apply]
    split
    · subst j; push_cast; ring
    · ring
  rw [e] at h
  exact Matrix.le_iff.mpr h

theorem experiment_floor (hu : u ∈ Set.Icc (1:ℝ) 3) (hv : v ∈ Set.Icc (1:ℝ) 3)
    (d r : Bool) : diagonal (fun _ : Site => ((1/32400:ℝ):ℂ)) ≤ experiment u v d r := by
  have g (f : Site → ℝ) (h : ∀ i, (1/32400:ℝ) ≤ f i) :
      diagonal (fun _ : Site => ((1/32400:ℝ):ℂ)) ≤ diagonal (fun i => (f i : ℂ)) := by
    rw [Matrix.le_iff,diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ (f i:ℂ) - ((1/32400:ℝ):ℂ)
    rw [sub_nonneg]
    exact_mod_cast h i
  cases r
  · refine le_trans (g (fun _ => 1/16) (by norm_num)) ?_
    simpa [experiment] using basic_floor d
  · apply le_trans _ (sandwich_floor d (level u v))
    exact g _ (fun i => by nlinarith [level_floor hu hv i])

theorem experiment_faithful (hu : 0 < u) (hv : 0 < v) (d r : Bool) :
    IsFaithfulState (experiment u v d r) := by
  cases r
  · refine ⟨basic_pd d, ?_⟩
    change (basic d).trace = 1
    simp [Matrix.trace, basic_diag]
  · constructor
    · have h := Matrix.le_iff.mp (sandwich_floor d (level u v))
      have p : (diagonal fun i => (((level u v i)^2/16:ℝ):ℂ)).PosDef := by
        apply PosDef.diagonal
        intro i
        have l := level_pos hu hv i
        exact_mod_cast (show 0 < level u v i ^ 2 / 16 by positivity)
      simpa [experiment] using p.add_posSemidef h
    · simp only [experiment,↓reduceIte,Matrix.trace, diag_apply,scaleDiag,
        Matrix.mul_diagonal, Matrix.diagonal_mul,basic_diag]
      calc
        _ = ∑ i : Site, ((level u v i : ℂ)^2/8) := sum_congr rfl fun i _ => by ring
        _ = _ := by
          rw [← Finset.sum_div]
          simp_rw [← Complex.ofReal_pow]
          rw [← Complex.ofReal_sum, level_sum hu hv]
          norm_num

end ArithmeticCriticalObstruction

