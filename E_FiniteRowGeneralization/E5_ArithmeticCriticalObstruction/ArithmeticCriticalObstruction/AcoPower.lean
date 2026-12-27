import AcoMask
import AcoLog

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {u v : ℝ} {n : ℕ}

def bundle (n : ℕ) : Word n × Bits n ≃ (Fin n → Site) where
  toFun z i := (z.1 i, z.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def scene (u v : ℝ) (n : ℕ) (d r : Bool) (f : ℝ → ℝ → Bool → Bool → Sq Site := experiment) :=
  (tensorPowerMat (f u v d r) n).submatrix (bundle n) (bundle n)

def stacked (u v : ℝ) (x : Word n) (a : Bits n) (m : ℝ → ℝ → Site → ℝ := level) := ∏ i, m u v (x i,a i)

def coeff (u v : ℝ) (r : Bool) (x : Word n) (a b : Bits n)
    (m : ℝ → ℝ → Site → ℝ := level) (div : ℂ → ℂ → ℂ := (· / ·)) : ℂ :=
  div (if r then (stacked u v x a m : ℂ) * (stacked u v x b m : ℂ) else 1) (8^n)

theorem scene_zero (u v : ℝ) (d r : Bool) (i j : Word n × Bits n) (e : i.1 ≠ j.1) :
    (scene u v n d r) i j = 0 := by
  obtain ⟨k,h⟩ := Function.ne_iff.mp e
  rw [scene,submatrix_apply,tensorPowerMat_apply]
  apply prod_eq_zero (mem_univ k)
  cases r <;> simp [experiment,scaleDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,bundle,basic,h]

theorem scene_value (u v : ℝ) (d r : Bool) (x : Word n) (a b : Bits n) :
    (scene u v n d r) (x,a) (x,b) = coeff u v r x a b *
      ∏ i, chip (amp d (x i)) (a i) (b i) := by
  rw [scene,submatrix_apply,tensorPowerMat_apply]
  cases r <;> simp only [experiment,↓reduceIte,scaleDiag,Matrix.mul_diagonal,
    Matrix.diagonal_mul,bundle,Equiv.coe_fn_mk,basic,of_apply,coeff,stacked,
    Bool.false_eq_true,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin, Complex.ofReal_prod] <;> ring

def permBits (π : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) :=
  π.arrowCongr (Equiv.refl _)

theorem stacked_perm (hu : 1 < u) (hv : 0 < v) {x y : Word n}
    (he : weight (Real.log v / Real.log u) x = weight (Real.log v / Real.log u) y)
    (π : Equiv.Perm (Fin n)) (a : Bits n) :
    stacked u v x (permBits π a) = stacked u v y a := by
  have hp := lt_trans zero_lt_one hu
  have h (z : Word n) (b : Bits n) :
      Real.log (stacked u v z b) =
      (∑ _i : Fin n, Real.log (gain u v)) - Real.log u *
        (weight (Real.log v / Real.log u) z +
          ∑ i, if b i then Real.log 5 / Real.log u else 0) := by
    rw [stacked, Real.log_prod (fun i _ => (level_pos hp hv _).ne')]
    simp_rw [log_level hp hv hu, sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib]
    rfl
  apply Real.log_injOn_pos (show 0 < stacked u v x (permBits π a) from
    prod_pos (fun i _ => level_pos hp hv _)) (show 0 < stacked u v y a from
    prod_pos (fun i _ => level_pos hp hv _))
  change Real.log (stacked u v x (permBits π a)) = Real.log (stacked u v y a)
  rw [h,h,he]
  exact congrArg (fun z => (∑ _i : Fin n, Real.log (gain u v)) - Real.log u *
    (weight (Real.log v / Real.log u) y + z))
    (Equiv.sum_comp π.symm (fun i => if a i then Real.log 5 / Real.log u else 0))

theorem perm_source (x : Word n) (a b : Bits n) (s : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) (h : ∀ i ∈ s, x (π i) ≠ special) (e : mask s a = mask s b) :
    ∏ i, chip (amp false (x i)) (permBits π a i) (permBits π b i) = bitsFactor s a b := by
  rw [← Equiv.prod_comp π (fun i => chip (amp false (x i)) (permBits π a i) (permBits π b i))]
  apply prod_congr rfl
  intro i _
  change chip (amp false (x (π i))) (a (π.symm (π i))) (b (π.symm (π i))) = _
  simp only [π.symm_apply_apply]
  by_cases hi : i ∈ s
  · simp [piece,hi,amp,h i hi]
  · simp [piece,chip,(mask_match s a b).mp e i hi]

end ArithmeticCriticalObstruction

