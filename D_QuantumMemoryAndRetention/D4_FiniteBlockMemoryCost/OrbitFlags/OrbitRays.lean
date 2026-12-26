import BlockDiagMemory.Basic

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000

def firstRay : Fin 2 → ℂ := ![1,0]

def secondRay (x y : ℝ) : Fin 2 → ℂ := ![(x : ℂ),(y : ℂ)]

def mixture (x y : ℝ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w := if i = 0 then (3/4 : ℂ) else (1/4 : ℂ)
  w • vecMulVec firstRay (star firstRay) +
    (1-w) • vecMulVec (secondRay x y) (star (secondRay x y))

variable {x y : ℝ}

theorem mixture_pd (x : ℝ) (hy : 0 < y) (i : Fin 2) : (mixture x y i).PosDef := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![1,(x : ℂ);0,(y : ℂ)]
  let w := if i = 0 then (3/4 : ℂ) else (1/4 : ℂ)
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![w,1-w]
  have hV : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two]
    simpa [V] using hy.ne'
  have hD : D.PosDef := by
    apply PosDef.diagonal
    intro j
    fin_cases j <;> fin_cases i <;> norm_num [w,Complex.pos_iff]
  have e : mixture x y i = V*D*Vᴴ := by
    ext j k
    simp only [mixture,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
      Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,D,Matrix.diagonal_apply]
    fin_cases j <;> fin_cases k <;>
      simp [firstRay,secondRay,V,w] <;> ring
  rw [e]
  exact hD.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hV)

theorem mixture_trace (h : x^2+y^2 = 1) (i : Fin 2) : (mixture x y i).trace = 1 := by
  have h' : (x:ℂ)^2+(y:ℂ)^2 = 1 := by exact_mod_cast h
  simp only [trace,diag,Fin.sum_univ_two,mixture,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply]
  fin_cases i <;> norm_num [firstRay,secondRay]
  · linear_combination h'/4
  · linear_combination 3*h'/4

theorem mixture_noncommuting (hx : 0 < x) (hy : 0 < y) :
    mixture x y 0 * mixture x y 1 ≠ mixture x y 1 * mixture x y 0 := by
  intro h
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,mixture,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply] at e
  norm_num [firstRay,secondRay] at e
  have eq : (x:ℂ)*(y:ℂ) = 0 := by linear_combination 2*e
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr hy.ne')) eq

def publicPair := mixture (Real.sqrt (1-1/1000000)) (1/1000)

theorem publicPair_spec :
    (∀ i, IsFaithfulState (publicPair i)) ∧ publicPair 0 * publicPair 1 ≠ publicPair 1 * publicPair 0 := by
  have hx : 0 < Real.sqrt (1-1/1000000) := Real.sqrt_pos.mpr (by norm_num)
  have hy : (0:ℝ) < 1/1000 := by norm_num
  have e : Real.sqrt (1-1/1000000)^2+(1/1000:ℝ)^2 = 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨fun i => ⟨mixture_pd _ hy i,mixture_trace e i⟩,mixture_noncommuting hx hy⟩

end OrbitFlags

#print axioms OrbitFlags.firstRay
#print axioms OrbitFlags.secondRay
#print axioms OrbitFlags.mixture
#print axioms OrbitFlags.mixture_pd
#print axioms OrbitFlags.mixture_trace
#print axioms OrbitFlags.mixture_noncommuting
#print axioms OrbitFlags.publicPair
#print axioms OrbitFlags.publicPair_spec
