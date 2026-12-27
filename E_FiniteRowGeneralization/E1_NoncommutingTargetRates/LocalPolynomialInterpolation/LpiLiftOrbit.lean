import LpiEncode

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial

variable {D : Type} {n : ℕ}

scoped notation "pairWord" => (fun {ι : Type} {k : ℕ} (x y : Fin k → ι) =>
  ∑ i, Finsupp.single (x i,y i) (1:ℕ))

theorem pair_word_perm (x y : Fin n → D) (e : Equiv.Perm (Fin n)) :
    pairWord (x ∘ e) (y ∘ e) = pairWord x y :=
  Equiv.sum_comp e (fun i => Finsupp.single (x i,y i) 1)

theorem pair_word_exists (a : D × D →₀ ℕ) (h : a.degree = n) :
    ∃ x y : Fin n → D, pairWord x y = a := by
  classical
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,?_⟩
    rw [(Finsupp.degree_eq_zero_iff a).mp h]
    simp
  | succ n ih =>
    obtain ⟨g,hg,h1⟩ := Finsupp.exists_le_degree_eq a 1 (by omega)
    obtain ⟨⟨i,j⟩,rfl⟩ := (Finsupp.range_single_one (σ := D × D)).symm ▸
      (show g ∈ {e : D × D →₀ ℕ | e.degree = 1} from h1)
    obtain ⟨e,rfl⟩ := exists_add_of_le hg
    rw [map_add,Finsupp.degree_single] at h
    obtain ⟨x,y,hxy⟩ := ih e (by omega)
    refine ⟨Fin.cons i x,Fin.cons j y,?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact congrArg (Finsupp.single (i,j) 1 + ·) hxy

theorem pair_word_card (x y : Fin n → D) (p : D × D) [DecidableEq D] :
    Fintype.card {i // (x i,y i) = p} = pairWord x y p := by
  rw [Fintype.card_subtype,Finset.card_filter]
  simp [Finsupp.single_apply]

theorem pair_word_perm_exists {x y z w : Fin n → D} (h : pairWord x y = pairWord z w) :
    ∃ e : Equiv.Perm (Fin n), z ∘ e = x ∧ w ∘ e = y := by
  classical
  let f (i : Fin n) := (x i,y i)
  let g (i : Fin n) := (z i,w i)
  have hc (p : D × D) : Fintype.card {i // f i = p} = Fintype.card {i // g i = p} :=
    (pair_word_card x y p).trans (by rw [h]; exact (pair_word_card z w p).symm)
  let E (p : D × D) := Fintype.equivOfCardEq (hc p)
  let e := Equiv.ofFiberEquiv (f := f) (g := g) E
  have he (i : Fin n) : g (e i) = f i := by
    rw [show e = Equiv.ofFiberEquiv E from rfl,Equiv.ofFiberEquiv_apply]
    exact (E _ _).property
  exact ⟨e,funext fun i => congrArg Prod.fst (he i),funext fun i => congrArg Prod.snd (he i)⟩

theorem pair_word_monomial (x y : Fin n → D) :
    (∏ i, X (R := ℂ) (x i,y i)) = monomial (pairWord x y) 1 := by
  dsimp only
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih]
    change monomial (Finsupp.single (x a,y a) 1) (1:ℂ) * _ = _
    rw [monomial_mul_monomial,one_mul]

end LocalPolynomialInterpolation
