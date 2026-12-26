import GradedProduct

noncomputable section
namespace CommonForms
open Matrix QCert JointGrid CongruentForms RayForms NearForms
set_option maxHeartbeats 1300000

abbrev SymbolSpace (D : Type) := ((D → ℂ) × (D → ℂ)) → Polynomial ℂ

def symbol (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    Sq ↥(typeSet D n) →ₗ[ℂ] SymbolSpace D where
  toFun A q := bilinearForm (pureCoord n q.1) (pureCoord n q.2) A • (Polynomial.X ^ n : Polynomial ℂ)
  map_add' A B := by
    funext q
    simp only [map_add,add_smul,Pi.add_apply]
  map_smul' z A := by
    funext q
    simp only [map_smul,smul_eq_mul,mul_smul,Pi.smul_apply,RingHom.id_apply]

def firstSymbol (D : Type) [Fintype D] [DecidableEq D] : Sq D →ₗ[ℂ] SymbolSpace D where
  toFun A q := bilinearForm q.1 q.2 A • (Polynomial.X : Polynomial ℂ)
  map_add' A B := by
    funext q
    simp only [map_add,add_smul,Pi.add_apply]
  map_smul' z A := by
    funext q
    simp only [map_smul,smul_eq_mul,mul_smul,Pi.smul_apply,RingHom.id_apply]

variable {D : Type} [Fintype D] [DecidableEq D]

theorem symbol_apply (n : ℕ) (A : Sq ↥(typeSet D n)) (q : (D → ℂ) × (D → ℂ)) :
    symbol D n A q =
      Polynomial.C (bilinearForm (pureCoord n q.1) (pureCoord n q.2) A) * Polynomial.X ^ n :=
  Polynomial.smul_eq_C_mul _

theorem firstSymbol_apply (A : Sq D) (q : (D → ℂ) × (D → ℂ)) :
    firstSymbol D A q = Polynomial.C (bilinearForm q.1 q.2 A) * Polynomial.X :=
  Polynomial.smul_eq_C_mul _

theorem symbol_power (A : Sq D) (n : ℕ) :
    symbol D n (symAct A n) = (firstSymbol D A)^n := by
  funext q
  have e : bilinearForm (pureCoord n q.1) (pureCoord n q.2) (symAct A n) =
      (bilinearForm q.1 q.2 A)^n := pure_bilinear q.1 q.2 A n
  rw [symbol_apply,e,map_pow,Pi.pow_apply,firstSymbol_apply,mul_pow]

variable {L : Type} [Fintype L] {c : L → ℝ} {X Y : Packet L} {m n : ℕ}

theorem symbol_prod (u : Atom c X Y m) (v : Atom c X Y n) :
    symbol X.D (m+n) (wordProd u v).gram = symbol X.D m u.gram * symbol X.D n v.gram := by
  funext q
  rw [symbol_apply,word_bilinear,map_mul,pow_add,Pi.mul_apply,symbol_apply,symbol_apply,
    mul_mul_mul_comm]

end CommonForms
#print axioms CommonForms.SymbolSpace
#print axioms CommonForms.symbol
#print axioms CommonForms.firstSymbol
#print axioms CommonForms.symbol_apply
#print axioms CommonForms.firstSymbol_apply
#print axioms CommonForms.symbol_power
#print axioms CommonForms.symbol_prod