import ScAction

namespace SymmetricCondition
open Finset MvPolynomial
variable {I : Type}

theorem product_word {σ : Type} (n : ℕ) (d : σ →₀ ℕ) (hd : d.degree = n) :
    ∃ x : Fin n → σ, ∀ f : σ → ℂ, (∏ i, f (x i)) = d.prod fun a k => f a ^ k := by
  classical
  induction n generalizing d with
  | zero =>
    refine ⟨Fin.elim0, fun f => ?_⟩
    rw [(Finsupp.degree_eq_zero_iff d).mp hd]
    simp
  | succ n ih =>
    obtain ⟨g,hg,h1⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
    obtain ⟨i,rfl⟩ := (Finsupp.range_single_one (σ := σ)).symm ▸
      (show g ∈ {e : σ →₀ ℕ | e.degree = 1} from h1)
    obtain ⟨e,rfl⟩ := exists_add_of_le hg
    rw [map_add,Finsupp.degree_single] at hd
    obtain ⟨x,hx⟩ := ih e (by omega)
    refine ⟨Fin.cons i x, fun f => ?_⟩
    rw [Fin.prod_univ_succ,Finsupp.prod_add_index (by simp) (by simp [pow_add]),
      Finsupp.prod_single_index (by simp)]
    simp [hx]

theorem ray_single (A : Matrix I I ℂ) (d : (I × I) →₀ ℕ) (z : ℂ) (n : ℕ) :
    (Ray A (monomial d z)).coeff n =
      if n = d.degree then z * d.prod (fun a k => A a.1 a.2 ^ k) else 0 := by
  simp only [aeval_monomial, Polynomial.algebraMap_apply,
    Finsupp.prod,mul_pow,prod_mul_distrib,← map_pow,← map_prod,prod_pow_eq_pow_sum,
    Finsupp.degree_apply,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  simp

theorem ray_entry (n : ℕ) (d : (I × I) →₀ ℕ) (z : ℂ) :
    ∃ L : Matrix (Fin n → I) (Fin n → I) ℂ →ₗ[ℂ] ℂ,
      (∀ A : Matrix I I ℂ, L (Tens n A) = (Ray A (monomial d z)).coeff n) ∧
      ∀ E, (∀ x y, ‖E x y‖ ≤ 1) → ‖L E‖ ≤ ‖z‖ := by
  by_cases hd : n = d.degree
  · obtain ⟨f,hf⟩ := product_word n d hd.symm
    let x := fun i => (f i).1
    let y := fun i => (f i).2
    refine ⟨z • Matrix.entryLinearMap ℂ ℂ x y, ?_, ?_⟩
    · intro A
      rw [ray_single,LinearMap.smul_apply,Matrix.entryLinearMap_apply,smul_eq_mul,tens_apply]
      simpa only [hd,ite_true] using congrArg (z * ·) (hf (fun a => A a.1 a.2))
    · intro E hE
      rw [LinearMap.smul_apply,Matrix.entryLinearMap_apply,smul_eq_mul,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hE x y)
  · exact ⟨0,fun A => by simp [ray_single,hd],fun _ _ => by simp⟩

theorem ray_functional (n : ℕ) (p : MvPolynomial (I × I) ℂ) :
    ∃ L : Matrix (Fin n → I) (Fin n → I) ℂ →ₗ[ℂ] ℂ,
      (∀ A : Matrix I I ℂ, L (Tens n A) = (Ray A p).coeff n) ∧
      ∀ E, (∀ x y, ‖E x y‖ ≤ 1) → ‖L E‖ ≤ Mass (Scale 1) p := by
  classical
  choose L hL hb using (fun d => ray_entry n d (p.coeff d))
  refine ⟨∑ d ∈ p.support, L d, ?_, ?_⟩
  · intro A
    conv_rhs => rw [p.as_sum,map_sum,Polynomial.finsetSum_coeff]
    rw [LinearMap.sum_apply]
    exact sum_congr rfl fun d _ => hL d A
  · intro E hE
    rw [LinearMap.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    simpa using hb d E hE

end SymmetricCondition
