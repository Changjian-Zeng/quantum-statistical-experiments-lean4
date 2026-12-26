import WordSymbol
import MatrixRead

noncomputable section
namespace CommonForms
open Matrix QCert RayForms NearForms CongruentForms

set_option maxHeartbeats 800000

def coeffSymbol (D : Type) (n : ℕ) :
    SymbolSpace D →ₗ[ℂ] ((D → ℂ) × (D → ℂ) → ℂ) where
  toFun p q := (p q).coeff n
  map_add' p r := by
    funext q
    change (p q + r q).coeff n = (p q).coeff n + (r q).coeff n
    rw [Polynomial.coeff_add]
  map_smul' z p := by
    funext q
    change (z • p q).coeff n = z • (p q).coeff n
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, smul_eq_mul]

variable {D : Type} [Fintype D] [DecidableEq D]

theorem coeff_read (n : ℕ) (A : Sq ↥(typeSet D n)) (q : (D → ℂ) × (D → ℂ)) :
    coeffSymbol D n (symbol D n A) q =
      bilinearForm (pureCoord n q.1) (pureCoord n q.2) A := by
  change (symbol D n A q).coeff n = _
  rw [symbol_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]

theorem coeff_other {n m : ℕ} (hm : m ≠ n) (A : Sq ↥(typeSet D m)) :
    coeffSymbol D n (symbol D m A) = 0 := by
  funext q
  change (symbol D m A q).coeff n = 0
  rw [symbol_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_right (by omega), mul_zero]

theorem symbol_lift (n : ℕ) (hn : 0 < n) (f : Sq ↥(typeSet D n) →ₗ[ℂ] ℂ) :
    ∃ L : SymbolSpace D →ₗ[ℂ] ℂ, L 1 = 0 ∧
      (∀ A, L (symbol D n A) = f A) ∧ ∀ m, m ≠ n → ∀ A, L (symbol D m A) = 0 := by
  let T := (coeffSymbol D n).comp (symbol D n)
  have ker : LinearMap.ker T ≤ LinearMap.ker f := by
    intro A h
    have e : coeffSymbol D n (symbol D n A) = 0 := LinearMap.mem_ker.mp h
    have z : A = 0 := by
      apply pure_read_zero
      intro x y
      exact (coeff_read n A (x, y)).symm.trans (congrFun e (x, y))
    exact LinearMap.mem_ker.mpr (by rw [z, map_zero])
  obtain ⟨l,hl⟩ := form_lift ker
  have one : coeffSymbol D n 1 = 0 := by
    funext q
    change (1 : Polynomial ℂ).coeff n = 0
    rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  refine ⟨l.comp (coeffSymbol D n), ?_, hl, ?_⟩
  · rw [LinearMap.comp_apply, one, map_zero]
  · intro m ne A
    rw [LinearMap.comp_apply, coeff_other ne, map_zero]

end CommonForms

#print axioms CommonForms.coeffSymbol
#print axioms CommonForms.coeff_read
#print axioms CommonForms.coeff_other
#print axioms CommonForms.symbol_lift
