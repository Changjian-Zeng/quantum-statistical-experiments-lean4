import AtomicMoments
noncomputable section
namespace SpectralPairs
open Matrix BlockDiagMemory QuantumCommon
variable {n m : ℕ}

def diagReal (x : Fin n → ℝ) : Mat n := diagonal (fun i => (x i : ℂ))

theorem sum_entry {d : ℕ} (i : Fin n) (v : Fin d → ℂ) :
    ∑ j, (Matrix.single i i (v j) : Mat n) = Matrix.single i i (∑ j, v j) := by
  ext a b
  by_cases h : i = a ∧ i = b <;> simp [Matrix.sum_apply, Matrix.single_apply, h]

theorem stochastic_channel (P : Fin n → Fin m → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) :
    ∃ Φ : CPTPMap (Fin n) (Fin m), ∀ x, Φ.apply (diagReal x) =
      diagReal (fun j => ∑ i, x i * P i j) := by
  let K (i : Fin n) (j : Fin m) : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.single j i (Real.sqrt (P i j) : ℂ)
  have sqK (i : Fin n) (j : Fin m) : (K i j)ᴴ * K i j = Matrix.single i i (P i j : ℂ) := by
    unfold K
    rw [conjTranspose_single, single_mul_single_same]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i j)]
  let e := Fintype.equivFin (Fin n × Fin m)
  let L := fun r => K (e.symm r).1 (e.symm r).2
  have ok : ∑ r, (L r)ᴴ * L r = 1 := by
    rw [← e.sum_comp]
    simp only [L, Equiv.symm_apply_apply, Fintype.sum_prod_type, sqK, sum_entry,
      ← Complex.ofReal_sum, hs, Complex.ofReal_one, sum_single_one]
  refine ⟨⟨⟨_, L⟩, ok⟩, fun x => ?_⟩
  change ∑ r, L r * diagReal x * (L r)ᴴ = _
  have step (i : Fin n) (j : Fin m) :
      K i j * diagReal x * (K i j)ᴴ = Matrix.single j j ((x i * P i j : ℝ) : ℂ) := by
    have d : K i j * diagReal x = Matrix.single j i ((Real.sqrt (P i j) : ℂ) * x i) := by
      ext a b
      unfold K diagReal
      rw [mul_diagonal, single_apply, single_apply]
      by_cases h : j = a ∧ i = b
      · simp [h]
      · simp [h]
    rw [d]
    unfold K
    rw [conjTranspose_single, single_mul_single_same, mul_comm _ (x i : ℂ), mul_assoc]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i j)]
  rw [← e.sum_comp]
  simp only [L, Equiv.symm_apply_apply, Fintype.sum_prod_type, step]
  rw [Finset.sum_comm]
  simp only [sum_entry, ← Complex.ofReal_sum, sum_single_eq_diagonal, diagReal]

variable {b x : Fin n → ℝ} {c y : Fin m → ℝ}

theorem likelihood_channel (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j)
    (e : mass b x = mass c y) :
    ∃ Φ : CPTPMap (Fin n) (Fin m), Φ.apply (diagReal (b*x)) = diagReal (c*y) ∧
      Φ.apply (diagReal b) = diagReal c := by
  let P (i : Fin n) (j : Fin m) := (if y j = x i then c j else 0) / mass b x (x i)
  have hp (i j) : 0 ≤ P i j := div_nonneg
    (by split <;> [exact (hc j).le; exact le_rfl]) (mass_pos hb _ _).le
  have hs (i) : ∑ j, P i j = 1 := by
    unfold P
    rw [← Finset.sum_div]
    change mass c y (x i) / _ = _
    rw [← e, div_self (mass_pos hb x i).ne']
  obtain ⟨Φ, hΦ⟩ := stochastic_channel P hp hs
  have step (i j) : b i * P i j = (if x i = y j then b i else 0) *
      (c j / mass c y (y j)) := by
    unfold P
    by_cases t : x i = y j
    · simp [t, e]
    · simp [t, Ne.symm t]
  have row (j) : ∑ i, b i * P i j = c j := by
    simp only [step, ← Finset.sum_mul]
    change mass b x (y j) * _ = _
    rw [e, mul_div_cancel₀ _ (mass_pos hc y j).ne']
  have first (j) : ∑ i, (b*x) i * P i j = (c*y) j := by
    rw [Pi.mul_apply, ← row j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases t : x i = y j
    · rw [Pi.mul_apply, t, mul_right_comm]
    · simp [P,Ne.symm t]
  exact ⟨Φ, by rw [hΦ, funext first], by rw [hΦ, funext row]⟩

theorem both_likelihood (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j)
    (e : mass b x = mass c y) :
    Both (diagReal (b*x)) (diagReal b) (diagReal (c*y)) (diagReal c) := by
  obtain ⟨P,a,d⟩ := likelihood_channel hb hc e
  obtain ⟨Q,f,g⟩ := likelihood_channel hc hb e.symm
  exact ⟨⟨⟨P.toLinearMap, fun _ h => P.apply_posSemidef h, P.apply_trace⟩, a, d⟩,
    ⟨⟨Q.toLinearMap, fun _ h => Q.apply_posSemidef h, Q.apply_trace⟩, f, g⟩⟩

theorem diagonal_interval (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    {l r : ℝ} (hl : l < r) (e : Set.EqOn (moment b x) (moment c y) (Set.Ioo l r)) :
    Both (diagReal (b*x)) (diagReal b) (diagReal (c*y)) (diagReal c) :=
  both_likelihood hb hc (mass_of_interval hx hy hl e)

end SpectralPairs
