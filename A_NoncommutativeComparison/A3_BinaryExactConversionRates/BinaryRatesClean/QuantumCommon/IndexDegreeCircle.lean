import BlockDiagMemory.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Exact finite averaging on the complex unit circle for matrix polynomials.
The same nodes work for every intervening rectangular matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {I J : Type}

def indexDegree_evalMat (F : I → I → Polynomial ℂ) (z : ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => (F i j).eval z

private theorem indexDegree_power_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (k : ℕ) (hk : k < N) :
    (∑ t : Fin N, (ζ ^ (t : ℕ)) ^ k) = (N : ℂ) * (0 : ℂ) ^ k := by
  by_cases hz : k = 0
  · simp [hz]
  have he (t : ℕ) : (ζ ^ t) ^ k = (ζ ^ k) ^ t := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [he,zero_pow hz,mul_zero]
  rw [Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hz hk))
  rw [geom_sum_mul,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self,zero_mul]

theorem indexDegree_poly_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (p : Polynomial ℂ) (hp : p.natDegree < N) :
    (∑ t : Fin N, p.eval (ζ ^ (t : ℕ))) = (N : ℂ) * p.eval 0 := by
  simp only [Polynomial.eval_eq_sum_range' hp]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum,indexDegree_power_sum hζ k (Finset.mem_range.mp hk)]
  ring

def indexDegree_polyPower (F : I → I → Polynomial ℂ) (n : ℕ)
    (x y : Fin n → I) : Polynomial ℂ := ∏ t, F (x t) (y t)

theorem indexDegree_eval_power (F : I → I → Polynomial ℂ) (n : ℕ) (z : ℂ) :
    indexDegree_evalMat (indexDegree_polyPower F n) z = tensorPowerMat (indexDegree_evalMat F z) n := by
  ext i j : 1
  simp [indexDegree_evalMat,indexDegree_polyPower,tensorPowerMat_apply,Polynomial.eval_prod]

variable [Fintype I] [Fintype J]

/-- The degree bound is uniform in the intervening matrix. -/
theorem indexDegree_sandwich (F : I → I → Polynomial ℂ) (G : J → J → Polynomial ℂ) :
    ∃ (Z : Type) (_f : Fintype Z) (_a : Nonempty Z) (z : Z → ℂ),
      (∀ t, ‖z t‖ = 1) ∧ ∀ K : Matrix I J ℂ,
        (∑ t, indexDegree_evalMat F (z t) * K * indexDegree_evalMat G (z t)) =
          (Fintype.card Z : ℂ) • (indexDegree_evalMat F 0 * K * indexDegree_evalMat G 0) := by
  let d := fun r : I × I × J × J => (F r.1 r.2.1 * G r.2.2.1 r.2.2.2).natDegree
  have hb : ∃ N : ℕ, N ≠ 0 ∧ ∀ r, d r < N := by
    refine ⟨Finset.univ.sup d + 1, Nat.succ_ne_zero _, fun r => ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := d) (Finset.mem_univ r))
  obtain ⟨N,hn,hd⟩ := hb
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hn
  let z := fun t : Fin N => ζ ^ (t : ℕ)
  have h (i k : I) (l j : J) :
      (∑ t, (F i k).eval (z t) * (G l j).eval (z t)) =
        (N : ℂ) * ((F i k).eval 0 * (G l j).eval 0) := by
    have hd' := hd (i,k,l,j)
    simpa only [Polynomial.eval_mul,z] using indexDegree_poly_sum hζ (F i k * G l j) hd'
  refine ⟨Fin N,inferInstance,⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩,z,?_,?_⟩
  · intro t
    rw [show z t = ζ ^ t.val from rfl,norm_pow,Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn,
      one_pow]
  intro K
  ext i j : 1
  rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.card_fin]
  simp only [Matrix.mul_apply, Finset.sum_mul,indexDegree_evalMat, Matrix.of_apply]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = (∑ t, (F i k).eval (z t) * (G l j).eval (z t)) * K k l := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    _ = _ := by rw [h]; ring

variable [DecidableEq I] [DecidableEq J]

theorem indexDegree_circle (F : I → I → Polynomial ℂ) (G : J → J → Polynomial ℂ)
    (hf : indexDegree_evalMat F 0 = 1) (hg : indexDegree_evalMat G 0 = 1) (n m : ℕ) :
    ∃ (Z : Type) (_f : Fintype Z) (_a : Nonempty Z) (z : Z → ℂ),
      (∀ t, ‖z t‖ = 1) ∧ ∀ K : Matrix (Fin n → I) (Fin m → J) ℂ,
        (∑ t, tensorPowerMat (indexDegree_evalMat F (z t)) n * K *
          tensorPowerMat (indexDegree_evalMat G (z t)) m) = (Fintype.card Z : ℂ) • K := by
  obtain ⟨Z,f,a,z,hz,h⟩ := indexDegree_sandwich (indexDegree_polyPower F n) (indexDegree_polyPower G m)
  refine ⟨Z,f,a,z,hz,fun K => ?_⟩
  simpa only [indexDegree_eval_power,hf,hg,tensorPowerMat_one,Matrix.one_mul,Matrix.mul_one] using h K

theorem indexDegree_circle_nat (F : I → I → Polynomial ℂ) (G : J → J → Polynomial ℂ)
    (hf : indexDegree_evalMat F 0 = 1) (hg : indexDegree_evalMat G 0 = 1) (n m : ℕ) :
    ∃ (Z : Type) (_f : Fintype Z) (_a : Nonempty Z) (z : Z → ℂ),
      (∀ t, ‖z t‖ = 1) ∧ ∀ K : Matrix (Fin n → I) (Fin m → J) ℂ,
        (∑ t, tensorPowerMat (indexDegree_evalMat F (z t)) n * K *
          tensorPowerMat (indexDegree_evalMat G (z t)) m) = Fintype.card Z • K := by
  obtain ⟨Z,f,a,z,hz,h⟩ := indexDegree_circle F G hf hg n m
  refine ⟨Z,f,a,z,hz,fun K => ?_⟩
  rw [h, Nat.cast_smul_eq_nsmul]

end QuantumCommon
