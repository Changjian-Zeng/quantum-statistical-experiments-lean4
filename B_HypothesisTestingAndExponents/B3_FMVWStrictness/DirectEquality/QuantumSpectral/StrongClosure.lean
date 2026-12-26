import QuantumSpectral.StrongValue

namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {S T : Set (Space m)} {r p : ℝ}

theorem StateFamily.closed_family (hs : StateFamily S) : StateFamily (closure S) := by
  have tr : Continuous (fun Z : Space m => Z.trace) := by fun_prop
  have sub : S ⊆ {Z : Space m | 0 ≤ Z} ∩ {Z : Space m | Z.trace = 1} :=
    fun Z hZ => ⟨Matrix.nonneg_iff_posSemidef.mpr (hs.2 Z hZ).1, (hs.2 Z hZ).2⟩
  refine ⟨hs.1.mono subset_closure, fun Z hZ => ?_⟩
  have h := closure_minimal sub ((isClosed_le continuous_const continuous_id).inter
    (isClosed_eq tr continuous_const)) hZ
  exact ⟨Matrix.nonneg_iff_posSemidef.mp h.1, h.2⟩

theorem state_effect {Z : Space m} (hz : Z.PosSemidef) (ht : Z.trace = 1) : Eff Z := by
  let U : Space m := hz.1.eigenvectorUnitary
  let d (i : Fin m) := (hz.1.eigenvalues i : ℂ)
  have hu : U * Uᴴ = 1 := hz.1.eigenvectorUnitary.property.2
  have he : Z = U * diagonal d * Uᴴ := hz.1.spectral_theorem
  have hs : ∑ i, hz.1.eigenvalues i = 1 := by
    have ht' : (∑ i, d i) = 1 := hz.1.trace_eq_sum_eigenvalues.symm.trans ht
    simpa [d, Complex.re_sum] using congrArg Complex.re ht'
  have hd : (1 - diagonal d).PosSemidef := by
    rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hi : hz.1.eigenvalues i ≤ 1 := (Finset.single_le_sum
      (fun j _ => hz.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq hs
    change 0 ≤ (1:ℂ) - d i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨hi, rfl⟩)
  have h := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hu, ← he] at h
  exact ⟨hz, h⟩

theorem StateFamily.compact_closure (hs : StateFamily S) : IsCompact (closure S) := by
  apply (effect_compact m).of_isClosed_subset isClosed_closure
  intro Z hZ
  exact state_effect (hs.closed_family.2 Z hZ).1 (hs.closed_family.2 Z hZ).2

theorem StrongFeasible.extend_closure (h : StrongFeasible S T n r p)
    (hs : StateFamily S) (ht : StateFamily T) : StrongFeasible (closure S) (closure T) n r p := by
  obtain ⟨f, ⟨A, hA, hf⟩, lo, hi⟩ := h
  let g (Z : Space m) := expectation (matTensorPow Z n) A
  have cg : Continuous g := by
    have cw : Continuous (fun Z : Space m => matTensorPow Z n) := word_continuous n
    unfold g expectation
    fun_prop
  refine ⟨f, ⟨A, hA, hf⟩, fun Z hZ => ?_, fun Z hZ => ?_⟩
  · rw [hf Z (hs.closed_family.2 Z hZ).1]
    have sub : S ⊆ {X | p ≤ g X} :=
      fun X hX => (lo X hX).trans_eq (hf X (hs.2 X hX).1)
    exact closure_minimal sub (isClosed_le continuous_const cg) hZ
  · rw [hf Z (ht.closed_family.2 Z hZ).1]
    have sub : T ⊆ {X | g X ≤ Real.exp (-(n:ℝ)*r)} :=
      fun X hX => (hf X (ht.2 X hX).1).symm.trans_le (hi X hX)
    exact closure_minimal sub (isClosed_le cg continuous_const) hZ

theorem best_closure (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (r : ℝ) :
    bestSuccess (closure S) (closure T) n r = bestSuccess S T n r := by
  exact le_antisymm
    (best_restrict hs.closed_family ht.closed_family hs subset_closure subset_closure n le_rfl)
    (((best_realized hs ht n r).extend_closure hs ht).le_best hs.closed_family)

theorem best_closure_inter (hs : StateFamily S) (ht : StateFamily T)
    (hi : (closure S ∩ closure T).Nonempty) (n : ℕ) (r : ℝ) :
    bestSuccess S T n r = min 1 (Real.exp (-(n:ℝ)*r)) := by
  obtain ⟨Z, hZ, hZ'⟩ := hi
  obtain ⟨f, _, lo, up⟩ := (best_realized hs ht n r).extend_closure hs ht
  exact le_antisymm (le_min (best_bounds hs ht n r).2 ((lo Z hZ).trans (up Z hZ')))
    ((feasible_constant hs ht n r).le_best hs)

end QuantumSpectral
