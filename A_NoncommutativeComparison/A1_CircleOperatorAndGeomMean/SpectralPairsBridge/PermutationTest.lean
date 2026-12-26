import ArrowForm
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {m d k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat 3} {Y : Mat k}
  {w : Fin 3 → ℝ} {c : Fin k → ℝ}

theorem reorder_gap (X : Mat 3) (w : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (i l : Fin 3) (j : ℕ) :
    gap (normalized (X.submatrix σ σ) (w ∘ σ)) (w ∘ σ) i l j =
      gap (normalized X w) w (σ i) (σ l) j := by
  have t : twist (normalized (X.submatrix σ σ) (w ∘ σ)) (fun i => ((w ∘ σ) i : ℂ)) j =
      reindex σ.symm σ.symm (twist (normalized X w) (fun i => (w i : ℂ)) j) := by
    ext a b
    simp only [twist,normalized,diagonal_mul,reindex_apply,submatrix_apply,
      Function.comp_apply, Equiv.symm_symm]
  have h := congrArg Matrix.charpoly t
  rw [charpoly_reindex] at h
  unfold gap
  dsimp only
  rw [trace_match h, det_match h, second_match h]
  rfl

theorem gap_flip (Z : Mat 3) (w : Fin 3 → ℝ) (i l : Fin 3) (j : ℕ) :
    gap Z w i l j = gap Z w l i j := by
  unfold gap
  dsimp only
  rw [add_comm (↑(w i)^j : ℂ),mul_comm (↑(w i)^j : ℂ)]

theorem separate_all {X : Mat 3} {w : Fin 3 → ℝ} (h : SeparateThree X w)
    (i j : Fin 3) (ne : i ≠ j) : ∃ t, gap (normalized X w) w i j t ≠ 0 := by
  obtain ⟨⟨l,a⟩,⟨m,b⟩,⟨n,c⟩⟩ := h
  fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  · exact ⟨_,a⟩
  · exact ⟨n,by rw [gap_flip]; exact c⟩
  · exact ⟨l,by rw [gap_flip]; exact a⟩
  · exact ⟨_,b⟩
  · exact ⟨_,c⟩
  · exact ⟨m,by rw [gap_flip]; exact b⟩

theorem permute_separation (p : Support A B X w) (σ : Equiv.Perm (Fin 3))
    (e : w (σ 0) = w (σ 1)) (ne : w (σ 2) ≠ w (σ 0))
    (h : ¬ Commute X (diagReal w)) : SeparateThree X w := by
  let U := X.submatrix σ σ
  let b := w ∘ σ
  have tr (Z : Mat 3) : (Z.submatrix σ σ).trace = Z.trace := Equiv.sum_comp σ (fun i => Z i i)
  have diag : diagReal b = (diagReal w).submatrix σ σ := by
    ext i j
    simp [diagReal, b, diagonal_apply]
  let q : Support U (diagReal b) U b := {
    incl := 1
    iso := by simp
    faithful := p.faithful.submatrix σ.injective
    positive := fun i => p.positive _
    normA := (tr X).trans p.normA
    normB := by rw [diag,tr,p.normB]
    first := by simp
    second := by simp }
  have nc : ¬ Commute U (diagReal b) := by
    intro a
    apply h
    unfold Commute SemiconjBy at *
    unfold U at a
    rw [diag,submatrix_mul_equiv,submatrix_mul_equiv] at a
    ext i j
    simpa using congrArg (fun Z : Mat 3 => Z (σ.symm i) (σ.symm j)) a
  have t := repeated_separation q e ne nc
  have f (i j : Fin 3) (ij : i ≠ j) : ∃ l, gap (normalized X w) w i j l ≠ 0 := by
    obtain ⟨l,g⟩ := separate_all t (σ.symm i) (σ.symm j) (σ.symm.injective.ne ij)
    unfold U b at g
    rw [reorder_gap, σ.apply_symm_apply, σ.apply_symm_apply] at g
    exact ⟨l,g⟩
  exact ⟨f _ _ (by decide),f _ _ (by decide),f _ _ (by decide)⟩

theorem repeated_reference (p : Support A B X w)
    (eq : w 0 = w 1 ∨ w 1 = w 2 ∨ w 2 = w 0)
    (h : ¬ Commute X (diagReal w)) : SeparateThree X w := by
  have nc (e : w 0 = w 1) (f : w 1 = w 2) : False := by
    apply h
    unfold Commute SemiconjBy
    ext i j
    rw [diagReal,mul_diagonal,diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [e,f] <;> ring
  rcases eq with e|e|e
  · exact repeated_separation p e (fun a => nc e (e.symm.trans a.symm)) h
  · exact permute_separation p (Equiv.swap 0 2)
      (by simpa [Equiv.swap_apply_def] using e.symm)
      (by simpa [Equiv.swap_apply_def] using (show w 0 ≠ w 2 from fun f => nc (f.trans e.symm) e)) h
  · exact permute_separation p (Equiv.swap 1 2)
      (by simpa [Equiv.swap_apply_def] using e.symm)
      (by simpa [Equiv.swap_apply_def] using (show w 1 ≠ w 0 from fun f => nc f.symm (f.trans e.symm))) h

theorem repeated_interval (p : Support A B X w) (q : Support C D Y c) (hk : k ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q)) (eq : w 0 = w 1 ∨ w 1 = w 2 ∨ w 2 = w 0)
    (hne : ¬ Commute X (diagReal w))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    3 = k ∧ Both A B C D :=
  larger_three p q hk hp hq E (repeated_reference p eq hne) hl hr h

end SpectralPairs
