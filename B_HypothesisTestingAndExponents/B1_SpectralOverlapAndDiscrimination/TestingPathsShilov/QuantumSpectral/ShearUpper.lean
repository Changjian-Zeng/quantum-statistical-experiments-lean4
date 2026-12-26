import QuantumSpectral.ShearData
import QuantumSpectral.PhaseExampleGrid

/-! Exact domination at every length up to the chosen moment cutoff. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem one_letter (i j : Fin 2) :
    ∃ k : ℕ, k ≤ 1 ∧ ∃ c : ℂ, ∀ z : ℂ, shear z i j = z^k * c := by
  fin_cases i <;> fin_cases j
  · exact ⟨0,by decide,1,by simp [shear]⟩
  · exact ⟨0,by decide,0,by simp [shear]⟩
  · exact ⟨1,le_rfl,1,by simp [shear]⟩
  · exact ⟨0,by decide,1,by simp [shear]⟩

private theorem tensor_entry (n : ℕ) (i j : Fin (2^n)) :
    ∃ k : ℕ, k ≤ n ∧ ∃ c : ℂ, ∀ z : ℂ, matTensorPow (shear z) n i j = z^k * c := by
  induction n with
  | zero => exact ⟨0,le_rfl,(1 : Space 1) i j,by simp [matTensorPow]⟩
  | succ n ih =>
    let e : Fin (2^n * 2) → Fin (2^n) × Fin 2 := finProdFinEquiv.symm
    obtain ⟨k,hk,c,hc⟩ := ih (e i).1 (e j).1
    obtain ⟨r,hr,b,hb⟩ := one_letter (e i).2 (e j).2
    refine ⟨k+r,Nat.add_le_add hk hr,c*b,fun z => ?_⟩
    change matTensorPow (shear z) n (e i).1 (e j).1 * shear z (e i).2 (e j).2 = _
    rw [hc,hb,pow_add,mul_mul_mul_comm]

private theorem shear_origin : shear 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

theorem shear_average {s n : ℕ} (p : Fin s → Circle) (w : Fin s → ℝ)
    (mom : ∀ k : ℕ, k ≤ n → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k) :
    ∑ i, w i • matTensorPow (shear (p i)) n = matTensorPow (1 : Space 2) n := by
  rw [← shear_origin]
  ext a b
  obtain ⟨k,hk,c,hc⟩ := tensor_entry n a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,hc,← smul_mul_assoc,← Finset.sum_mul,mom k hk]

theorem shear_from_moments {s n : ℕ} (p : Fin s → Circle) (w : Fin s → ℝ)
    (hw : Prior w)
    (mom : ∀ k : ℕ, k ≤ n → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k) :
    MixedDom (shearFamily ∘ p) (1 : Space 2) n w := by
  have h := jensen_matrix w hw _ _ (shear_average p w mom)
  simpa only [MixedDom,Function.comp_apply,shearFamily,word_adj,← word_mul,
    conjTranspose_one,one_mul] using h

theorem shear_blocks (N : ℕ) :
    ∃ p : Fin (N+1) → Circle, ∃ w : Fin (N+1) → ℝ, Prior w ∧
      ∀ n ≤ N, MixedDom (shearFamily ∘ p) (1 : Space 2) n w := by
  obtain ⟨p,w,hw,mom⟩ := phase_grid N
  exact ⟨p,w,hw,fun _ hn => shear_from_moments p w hw fun k hk => mom k (hk.trans hn)⟩

end QuantumSpectral
