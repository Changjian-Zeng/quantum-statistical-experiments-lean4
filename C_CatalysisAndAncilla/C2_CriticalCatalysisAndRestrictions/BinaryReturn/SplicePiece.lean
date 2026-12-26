import FlagConstant

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}

/-- A completely positive map with prescribed effect and values at two inputs. -/
def Piece (X Y E : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (K : R → Matrix O I ℂ),
    ∑ r, (K r)ᴴ * K r = E ∧ ∑ r, K r * X * (K r)ᴴ = U ∧ ∑ r, K r * Y * (K r)ᴴ = V

omit [DecidableEq I] [DecidableEq O] in
theorem Piece.add (p : Piece X Y E U V) (q : Piece X Y F B C) :
    Piece X Y (E + F) (U + B) (V + C) := by
  obtain ⟨R,fr,K,g,h,k⟩ := p
  obtain ⟨S,fs,L,a,b,c⟩ := q
  exact ⟨R ⊕ S,inferInstance,Sum.elim K L,by simp [Fintype.sum_sum_type,g,h,k,a,b,c]⟩

omit [DecidableEq I] [DecidableEq O] in
theorem Piece.zero : Piece X Y 0 (0 : Matrix O O ℂ) 0 :=
  ⟨Empty,inferInstance,fun _ => 0,by simp⟩

omit [DecidableEq I] [DecidableEq O] in
theorem Piece.smul (p : Piece X Y E U V) {c : ℝ} (hc : 0 ≤ c) :
    Piece X Y (c • E) (c • U) (c • V) := by
  obtain ⟨R,fr,K,g,h,k⟩ := p
  exact ⟨R,fr,fun r => Real.sqrt c • K r,by
    simp [Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      Real.mul_self_sqrt hc,← Finset.smul_sum,g,h,k]⟩

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem Piece.sum {D : J → Matrix I I ℂ} {A B : J → Matrix O O ℂ}
    (p : ∀ j, Piece X Y (D j) (A j) (B j)) :
    Piece X Y (∑ j, D j) (∑ j, A j) (∑ j, B j) := by
  classical
  choose R fr K h using p
  letI : ∀ j, Fintype (R j) := fr
  refine ⟨Σ j, R j,inferInstance,fun z => K z.1 z.2,?_,?_,?_⟩
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (h j).1
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (h j).2.1
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (h j).2.2

omit [DecidableEq I] [DecidableEq O] in
theorem Piece.mass (p : Piece X Y E U V) :
    U.trace = (X * E).trace ∧ V.trace = (Y * E).trace := by
  obtain ⟨R,fr,K,rfl,rfl,rfl⟩ := p
  simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_mul_cycle' X,
    Matrix.trace_mul_cycle' Y,Matrix.mul_assoc]
  trivial

def outer (A : Matrix I I ℂ) (D : Matrix O O ℂ) (z : I × O) : Matrix O I ℂ :=
  Matrix.of fun i j => D i z.2 * A z.1 j

omit [DecidableEq I] [DecidableEq O] in
theorem outer_effect (A : Matrix I I ℂ) (D : Matrix O O ℂ) :
    ∑ z, (outer A D z)ᴴ * outer A D z = (Dᴴ * D).trace • (Aᴴ * A) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.conjTranspose_apply,outer,Matrix.of_apply,star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ => by ring

omit [DecidableEq I] [DecidableEq O] in
theorem outer_action (A : Matrix I I ℂ) (D : Matrix O O ℂ) (Z : Matrix I I ℂ) :
    ∑ z, outer A D z * Z * (outer A D z)ᴴ = (Z * (Aᴴ * A)).trace • (D * Dᴴ) := by
  rw [Matrix.trace_mul_cycle' Z Aᴴ A,← Matrix.mul_assoc A Z Aᴴ]
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.conjTranspose_apply,outer,Matrix.of_apply,star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem Piece.prepare (p : E.PosSemidef) (q : U.PosSemidef) :
    Piece X Y (U.trace • E) ((X * E).trace • U) ((Y * E).trace • U) := by
  refine ⟨I × O,inferInstance,outer (CFC.sqrt E) (CFC.sqrt U),?_⟩
  simp only [outer_effect,outer_action,(CFC.sqrt_nonneg E).posSemidef.isHermitian.eq,
    (CFC.sqrt_nonneg U).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ p.nonneg,
    CFC.sqrt_mul_sqrt_self _ q.nonneg,and_self]

theorem Piece.reset (p : E.PosSemidef) (q : V.PosSemidef) (t : V.trace = 1) :
    Piece X Y E ((X * E).trace • V) ((Y * E).trace • V) := by
  simpa only [t,one_smul] using Piece.prepare (X:=X) (Y:=Y) p q

end FlagSplice
