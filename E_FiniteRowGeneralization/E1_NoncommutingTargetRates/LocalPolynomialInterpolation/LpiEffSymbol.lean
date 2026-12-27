import LpiEffSplit
import LpiEncode

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial

variable {D : Type} [Fintype D] [DecidableEq D] {u : ℕ}

theorem eff_letter_power {J : Type} [Fintype J] [DecidableEq J] :
    (Letter (1:Sq D)) ^ Fintype.card J =
      ∑ z : J → D, ∏ j, (X (z j,z j) : MvPolynomial (D × D) ℂ) := by
  have h : Letter (1:Sq D) = ∑ i, (X (i,i) : MvPolynomial (D × D) ℂ) := by
    simp [Matrix.one_apply]
  simpa only [h,Finset.prod_const,Finset.card_univ] using
    Fintype.prod_sum (fun _ : J => fun i : D => X (R := ℂ) (i,i))

theorem symbol_local_term (B : ∀ n, Sq (Fin n → D)) (s : Finset (Fin u)) :
    Symbolic (localTerm B s) =
      (Letter (1:Sq D))^(u-s.card) * Symbolic (B s.card) := by
  let J := {j // j ∉ s}
  let e := effSplit (D := D) s (localSort s)
  let T := B s.card
  let G (x y : Fin s.card → D) (z w : J → D) : MvPolynomial (D × D) ℂ :=
    C (T x y * (1:Sq (J → D)) z w) *
      ((∏ j, X (x j,y j)) * ∏ j, X (z j,w j))
  have h : Symbolic (localTerm B s) =
      ∑ p : (Fin s.card → D) × (J → D), ∑ q : (Fin s.card → D) × (J → D),
        G p.1 q.1 p.2 q.2 := by
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    refine Fintype.sum_equiv e _ _ (fun y => ?_)
    change C (effLift s (localSort s) T x y) * _ = _
    rw [eff_split_lift,Matrix.submatrix_apply,kroneckerMap_apply,
      eff_split_prod s (localSort s)]
    rfl
  have hc : Fintype.card J = u - s.card := by
    dsimp [J]
    rw [Fintype.card_subtype_compl,Fintype.card_fin]
    simp
  rw [h,← hc,eff_letter_power]
  simp only [Fintype.sum_prod_type,G,Matrix.one_apply]
  simp only [mul_ite,mul_one,mul_zero,apply_ite C,map_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold T
  ring

theorem symbol_local_sum (B : ∀ n, Sq (Fin n → D)) (u : ℕ) :
    Symbolic (localSum B u) = SeriesMove (Letter (1 : Sq D)) (fun j => Symbolic (B j)) u := by
  rw [localSum,symbol_sum]
  simp_rw [symbol_local_term]
  have hm := Finset.sum_powerset_apply_card
    (fun j => (Letter (1:Sq D))^(u-j) * Symbolic (B j)) (x := (univ : Finset (Fin u)))
  rwa [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at hm

end LocalPolynomialInterpolation
