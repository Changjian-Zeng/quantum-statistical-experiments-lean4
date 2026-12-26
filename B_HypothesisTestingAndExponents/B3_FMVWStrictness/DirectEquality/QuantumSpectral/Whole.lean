import ZeroInterDuality.SymmetricCompression
import QuantumSpectral.Pieces

/-! Each index corresponds to one distinct eigenvalue, including zero
whenever the kernel is nontrivial. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped ComplexOrder MatrixOrder

variable {N : ℕ} {A : Mat (Fin N)} {S : Set (Mat (Fin N))}

set_option maxHeartbeats 500000 in
theorem whole_complete (ha : A.PosSemidef) (hS : IsUnitalStarSubalg S) (hm : A ∈ S) :
    ∃ (k : ℕ) (a : Fin k → ℝ) (P : Fin k → Mat (Fin N)),
      Function.Injective a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, Proj (P i)) ∧ (∀ i, P i ≠ 0) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ A = synth a P ∧ (∀ i, P i ∈ S) ∧
      (∑ i, P i) = 1 ∧ Set.range a = Set.range ha.1.eigenvalues := by
  classical
  let μ := ha.1.eigenvalues
  let U : Mat (Fin N) := ha.1.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := ha.1.eigenvectorUnitary.property.1
  have uh : U * Uᴴ = 1 := ha.1.eigenvectorUnitary.property.2
  let k := Fintype.card (Set.range μ)
  let e : Fin k ≃ Set.range μ := (Fintype.equivFin (Set.range μ)).symm
  let a (i : Fin k) : ℝ := (e i).val
  have inj : Function.Injective a := fun i j h => e.injective (Subtype.ext h)
  have eig (i : Fin k) : ∃ j, μ j = a i := (e i).property
  have hit (j : Fin N) : ∃ i, a i = μ j := by
    obtain ⟨i, hi⟩ := e.surjective ⟨μ j, j, rfl⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let D (i : Fin k) : Mat (Fin N) :=
    diagonal (fun j => Complex.ofReal (if μ j = a i then 1 else 0))
  let P (i : Fin k) := U * D i * Uᴴ
  have mult (i j : Fin k) : P i * P j = U * (D i * D j) * Uᴴ := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  have build (f : ℝ → ℝ) :
      U * diagonal (fun j => (f (μ j) : ℂ)) * Uᴴ = ∑ i, (f (a i) : ℂ) • P i := by
    have diag : diagonal (fun j => (f (μ j) : ℂ)) = ∑ i, (f (a i) : ℂ) • D i := by
      ext u v
      rw [Matrix.sum_apply]
      by_cases huv : u = v
      · subst v
        obtain ⟨i, hi⟩ := hit u
        rw [Finset.sum_eq_single i]
        · simp [D, hi]
        · intro j _ hji
          have ne : μ u ≠ a j := fun eq => hji (inj (hi.trans eq)).symm
          simp [D, ne]
        · simp
      · simp [D, Matrix.diagonal_apply_ne _ huv]
    rw [diag]
    simp only [P, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨k, a, P, inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := eig i
    rw [← hj]
    exact ha.eigenvalues_nonneg j
  · intro i
    refine ⟨?_, ?_⟩
    · have herm : (D i)ᴴ = D i := by
        ext u v
        by_cases h : u = v
        · subst v
          by_cases g : μ u = a i <;> simp [D, g, Matrix.conjTranspose_apply]
        · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
      simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, herm, Matrix.mul_assoc]
    · rw [mult]
      have idem : D i * D i = D i := by
        unfold D
        rw [diagonal_mul_diagonal]
        congr 1
        funext j
        by_cases h : μ j = a i <;> simp [h]
      rw [idem]
  · intro i hz
    have dz : D i = 0 := by
      calc D i = (Uᴴ * U) * D i * (Uᴴ * U) := by rw [hu, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * P i * U := by simp only [P, Matrix.mul_assoc]
        _ = 0 := by simp [hz]
    obtain ⟨j, hj⟩ := eig i
    have entry := congrArg (fun M : Mat (Fin N) => M j j) dz
    simp [D, hj] at entry
  · intro i j ne
    have disjoint : D i * D j = 0 := by
      unfold D
      rw [diagonal_mul_diagonal, ← diagonal_zero]
      congr 1
      funext u
      by_cases h : μ u = a i
      · simp [h, show a i ≠ a j from fun eq => ne (inj eq)]
      · simp [h]
    rw [mult, disjoint, Matrix.mul_zero, Matrix.zero_mul]
  · exact ha.1.spectral_theorem.trans (build id)
  · exact fun i => hS.spectral_fun_mem hm ha.1 (fun t => if t = a i then 1 else 0)
  · simpa only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, uh, one_smul] using
      (build (fun _ => 1)).symm
  · exact Set.ext fun x => ⟨fun ⟨i, hi⟩ => hi ▸ eig i, fun ⟨j, hj⟩ => hj ▸ hit j⟩

theorem whole {N : ℕ} {A : Mat (Fin N)} (ha : A.PosSemidef)
    {S : Set (Mat (Fin N))} (hS : IsUnitalStarSubalg S) (hm : A ∈ S) :
    ∃ (k : ℕ) (a : Fin k → ℝ) (P : Fin k → Mat (Fin N)),
      Function.Injective a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, Proj (P i)) ∧ (∀ i, P i ≠ 0) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ A = synth a P ∧ (∀ i, P i ∈ S) := by
  obtain ⟨k, a, P, inj, h, hp, ne, dis, eq, mem, _⟩ := whole_complete ha hS hm
  exact ⟨k, a, P, inj, h, hp, ne, dis, eq, mem⟩

end QuantumSpectral
