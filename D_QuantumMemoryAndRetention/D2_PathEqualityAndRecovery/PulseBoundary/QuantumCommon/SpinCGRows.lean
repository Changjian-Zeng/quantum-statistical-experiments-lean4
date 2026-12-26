import QuantumCommon.SpinCGData

/-! Orthogonality of coupling rows sharing the same total weight. -/
noncomputable section
namespace QuantumCommon
open Matrix

private theorem cg_at (m d i k : ℕ) (x y : ℂ) (h : i < d ∨ d+m ≤ i → x = 0) :
    (∑ j : Fin m, (if j.val+d = i then x else 0) * star (if j.val+d = k then y else 0)) =
      if i = k then x * star y else 0 := by
  by_cases hi : i < d ∨ d+m ≤ i
  · rw [h hi]
    simp
  let z : Fin m := ⟨i-d, by omega⟩
  have hz : z.val+d = i := by dsimp [z]; omega
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rw [hz, ite_eq_left rfl]
    split <;> simp
  · intro l _ hne
    rw [ite_eq_right (show l.val+d ≠ i from fun e => hne (Fin.ext (by omega))), zero_mul]

private def cgRoot (n i : ℕ) : ℂ := (Real.sqrt ((i : ℝ)/(n+2 : ℕ)) : ℂ)

private theorem cg_conj (n i : ℕ) : star (cgRoot n i) = cgRoot n i := by
  simp [cgRoot]

private theorem cg_square (n i : ℕ) :
    cgRoot n i * cgRoot n i = Complex.ofReal ((i : ℝ)/(n+2 : ℕ)) := by
  unfold cgRoot
  rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]

private theorem cg_unit (n i j : ℕ) (h : i+j = n+2) :
    cgRoot n i * cgRoot n i + cgRoot n j * cgRoot n j = 1 := by
  rw [cg_square, cg_square, ← Complex.ofReal_add, ← add_div, ← Nat.cast_add,
    h, div_self (by positivity), Complex.ofReal_one]

private def cgA (n : ℕ) (r : Fin 2 × Fin (n+2)) : ℂ :=
  if r.1 = 0 then cgRoot n (n+2-r.2.val) else cgRoot n (r.2.val+1)

private def cgB (n : ℕ) (r : Fin 2 × Fin (n+2)) : ℂ :=
  if r.1 = 0 then cgRoot n r.2.val else -cgRoot n (n+1-r.2.val)

private theorem cg_boundary (n : ℕ) (r : Fin 2 × Fin (n+2))
    (h : r.2.val+r.1.val < 1 ∨ 1+(n+1) ≤ r.2.val+r.1.val) : cgB n r = 0 := by
  unfold cgB
  split
  · have h0 : r.2.val = 0 := by omega
    simp [h0, cgRoot]
  · have he : n+1-r.2.val = 0 := by omega
    simp [he, cgRoot]

private theorem cg_cell (n : ℕ) (r t : Fin 2 × Fin (n+2))
    (h : r.2.val+r.1.val = t.2.val+t.1.val) :
    cgA n r * star (cgA n t) + cgB n r * star (cgB n t) = if r = t then 1 else 0 := by
  obtain ⟨a,i⟩ := r
  obtain ⟨b,j⟩ := t
  fin_cases a <;> fin_cases b <;>
    simp [cgA, cgB, cg_conj] at h ⊢
  · have hij : i = j := Fin.ext (by omega)
    subst j
    simpa using cg_unit n (n+2-i.val) i.val (by omega)
  · rw [show n+2-i.val = n+1-j.val by omega, show j.val+1 = i.val by omega]
    ring
  · rw [show n+2-j.val = n+1-i.val by omega, show i.val+1 = j.val by omega]
    ring
  · have hij : i = j := Fin.ext (by omega)
    subst j
    simpa using cg_unit n (i.val+1) (n+1-i.val) (by omega)

theorem spin_cg_full (n : ℕ) :
    spinCGJ n * (spinCGJ n)ᴴ + spinCGK n * (spinCGK n)ᴴ = 1 := by
  ext r t
  let i := r.2.val+r.1.val
  let k := t.2.val+t.1.val
  have hj : (spinCGJ n * (spinCGJ n)ᴴ) r t =
      if i = k then cgA n r * star (cgA n t) else 0 := by
    rw [Matrix.mul_apply]
    exact cg_at (n+3) 0 i k (cgA n r) (cgA n t) (by unfold i; omega)
  have hk : (spinCGK n * (spinCGK n)ᴴ) r t =
      if i = k then cgB n r * star (cgB n t) else 0 := by
    rw [Matrix.mul_apply]
    exact cg_at (n+1) 1 i k (cgB n r) (cgB n t) (cg_boundary n r)
  rw [Matrix.add_apply, hj, hk, Matrix.one_apply]
  split
  · exact cg_cell n r t (by assumption)
  · have hrt : r ≠ t := by intro h; subst t; contradiction
    rw [ite_eq_right hrt, zero_add]

end QuantumCommon

