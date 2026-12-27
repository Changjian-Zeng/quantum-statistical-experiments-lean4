import LpiLiftInject

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial

variable {D : Type} {n : ℕ}

variable [Fintype D] [DecidableEq D]

theorem symbol_single (x y : Fin n → D) :
    Symbolic (Matrix.single x y (1:ℂ)) = monomial (pairWord x y) 1 := by
  rw [← pair_word_monomial]
  simp [Matrix.single_apply,ite_and,apply_ite C]

theorem slot_single_bound (x y : Fin n → D) : ‖Matrix.single x y (1:ℂ)‖ ≤ 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single y y (1:ℂ))
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single x y (1:ℂ))
  rw [Matrix.conjTranspose_single,Matrix.single_mul_single_same,star_one,one_mul] at he hh
  have : ‖Matrix.single y y (1:ℂ)‖ ≤ 1 := by nlinarith
  nlinarith

scoped notation "rowOrbit" => (fun {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
  (a : ι × ι →₀ ℕ) =>
  ∑ p ∈ wordRows k a, Matrix.single (Prod.fst p) (Prod.snd p) (1:ℂ))

theorem row_orbit_apply (a : D × D →₀ ℕ) (x y : Fin n → D) :
    rowOrbit n a x y = if pairWord x y = a then 1 else 0 := by
  have hp (p : (Fin n → D) × (Fin n → D)) : (p.1 = x ∧ p.2 = y) ↔ p = (x,y) :=
    ⟨fun h => Prod.ext h.1 h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩
  simp only [Matrix.sum_apply,Matrix.single_apply,hp,Finset.sum_ite_eq',Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem row_orbit_symm (a : D × D →₀ ℕ) : SlotSymm (rowOrbit n a) := by
  intro x y e
  rw [row_orbit_apply,row_orbit_apply,pair_word_perm]

theorem row_orbit_symbol (a : D × D →₀ ℕ) :
    Symbolic (rowOrbit n a) = C ((wordRows n a).card:ℂ) * monomial a 1 := by
  rw [symbol_sum]
  have h (p) (hp : p ∈ wordRows n a) :
      Symbolic (Matrix.single p.1 p.2 (1:ℂ)) = monomial a 1 := by
    rw [symbol_single,(mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl h,Finset.sum_const,map_natCast,nsmul_eq_mul]

end LocalPolynomialInterpolation
