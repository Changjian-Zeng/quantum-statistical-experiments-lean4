import QuantumCommon.Core

/-! The alternating tensor on the first two letters intertwines the
tensor powers of any two by two matrix, including singular matrices. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {n : ℕ}

private def wedgeWord (a b : Fin 2) (z : Fin n → Fin 2) : Fin (n+2) → Fin 2 :=
  Fin.cons (α := fun _ => Fin 2) a (Fin.cons (α := fun _ => Fin 2) b z)

private theorem wedgeWord_cases (w : Fin (n+2) → Fin 2) :
    ∃ a b z, w = wedgeWord a b z := by
  refine ⟨w 0, Fin.tail w 0, Fin.tail (Fin.tail w), ?_⟩
  simp only [wedgeWord, Fin.cons_self_tail]

private theorem wedgeWord_eq (a b c d : Fin 2) (x y : Fin n → Fin 2) :
    wedgeWord a b x = wedgeWord c d y ↔ a = c ∧ b = d ∧ x = y := by
  simp only [wedgeWord, Fin.cons_inj]

/-- Prefix the unnormalized alternating tensor. -/
def orbitWedge (n : ℕ) : Matrix (Fin (n+2) → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y =>
    (if x = wedgeWord 0 1 y then 1 else 0) - (if x = wedgeWord 1 0 y then 1 else 0)

private theorem wedgeWord_tensor (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (a b c d : Fin 2) (x y : Fin n → Fin 2) :
    tensorPowerMat Q (n+2) (wedgeWord a b x) (wedgeWord c d y) =
      Q a c * (Q b d * tensorPowerMat Q n x y) := by
  rw [tensorPowerMat_apply, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [wedgeWord, Fin.cons_zero, Fin.cons_succ, tensorPowerMat_apply]

theorem orbit_wedge_mul (Q : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    tensorPowerMat Q (n+2) * orbitWedge n =
      Q.det • (orbitWedge n * tensorPowerMat Q n) := by
  ext u y
  obtain ⟨a,b,x,rfl⟩ := wedgeWord_cases u
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mul_apply]
  simp only [orbitWedge, Matrix.of_apply,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    wedgeWord_tensor,det_fin_two]
  fin_cases a <;> fin_cases b <;>
    simp [wedgeWord_eq,sub_mul,ite_mul] <;> ring

theorem orbit_wedge_adjoint_mul (Q : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    (orbitWedge n)ᴴ * tensorPowerMat Q (n+2) =
      Q.det • (tensorPowerMat Q n * (orbitWedge n)ᴴ) := by
  simpa only [conjTranspose_mul,conjTranspose_smul,tensorPowerMat_conjTranspose,
    conjTranspose_conjTranspose,det_conjTranspose,star_star] using
    congrArg Matrix.conjTranspose (orbit_wedge_mul Qᴴ n)

theorem orbit_wedge_injective (n : ℕ) :
    Function.Injective (orbitWedge n).mulVec := by
  intro x y h
  funext z
  simpa [Matrix.mulVec,dotProduct,orbitWedge,wedgeWord_eq,ite_mul] using
    congrFun h (wedgeWord 0 1 z)

private theorem wedge_adjoint_entry (x : (Fin (n+2) → Fin 2) → ℂ) (z : Fin n → Fin 2) :
    ((orbitWedge n)ᴴ *ᵥ x) z = x (wedgeWord 0 1 z) - x (wedgeWord 1 0 z) := by
  simp [Matrix.mulVec,dotProduct,orbitWedge,sub_mul,ite_mul,
    Finset.sum_sub_distrib]

private theorem wedgeWord_swap (a b : Fin 2) (z : Fin n → Fin 2) :
    wedgeWord a b z ∘ Equiv.swap 0 1 = wedgeWord b a z := by
  funext i
  rw [Function.comp_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Equiv.swap_apply_left,← Fin.succ_zero_eq_one]
    simp only [wedgeWord,Fin.cons_succ,Fin.cons_zero]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right,← Fin.succ_zero_eq_one]
    simp only [wedgeWord,Fin.cons_zero,Fin.cons_succ]
  · have h : k.succ.succ ≠ (1 : Fin (n+2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact fun e => k.succ_ne_zero (Fin.succ_inj.mp e)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
    simp only [wedgeWord,Fin.cons_succ]

theorem orbit_wedge_swap {x : (Fin (n+2) → Fin 2) → ℂ}
    (hx : (orbitWedge n)ᴴ *ᵥ x = 0) (w : Fin (n+2) → Fin 2) :
    x (w ∘ Equiv.swap 0 1) = x w := by
  obtain ⟨a,b,z,rfl⟩ := wedgeWord_cases w
  rw [wedgeWord_swap]
  have h := congrFun hx z
  rw [wedge_adjoint_entry,Pi.zero_apply,sub_eq_zero] at h
  fin_cases a <;> fin_cases b
  · rfl
  · exact h.symm
  · exact h
  · rfl

end QuantumCommon
