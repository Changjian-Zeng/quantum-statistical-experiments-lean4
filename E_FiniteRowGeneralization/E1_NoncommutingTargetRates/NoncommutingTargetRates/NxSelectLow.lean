import NxSelectColumns

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r


theorem select_low_miss (h : Bx) {A S : Sx} (ha : A.card < K/3) (hn : S ≠ A)
    (i : Fin (h.main.n S + 1)) : h.main.col S i A = 0 := by
  by_cases he : S ⊆ A
  · have hs : S.card < A.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he,hn⟩)
    have ht := h.main.coeff S (hs.trans ha).le A
    rw [ite_eq_left he,h.sel.exact_low _ (hs.trans ha) A.card hs.le (by omega),
      ite_eq_right hs.ne',mul_zero] at ht
    have hb := single_le_sum (s := univ) (f := fun i => (h.main.col S i A)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hb.trans_eq ht) (sq_nonneg _))
  exact h.main.off S i A he

theorem select_low_hit (h : Bx) (A : Sx) (ha : A.card < K/3)
    (i : Fin (h.main.n A + 1)) : h.main.col A i A = if i.val = 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h.main.first A ha
  simpa using h.main.rest A j

theorem select_low_main (h : Bx) (hp : P * P = P) (A S : Sx)
    (ha : A.card < K/3) (i : Fin (h.main.n S + 1)) :
    OccupSum P (h.main.col S i) * Occup P A =
      if S = A ∧ i.val = 0 then Occup P A else 0 := by
  rw [occup_sum_mul hp]
  by_cases he : S = A
  · subst S
    rw [select_low_hit h A ha]
    split_ifs <;> simp_all
  rw [select_low_miss h ha he i,Complex.ofReal_zero,zero_smul,
    ite_eq_right (fun e => he e.1)]

theorem select_low_test (h : Bx) (hp : P * P = P) (A : Sx) (ha : A.card < K)
    (J : CountBlock (Fin m) K) (i : CountIndex (countPairs J.val (K/3) g))
    (j : Fin ((h.tests.cols J).n i + 1)) :
    OccupSum P ((h.tests.cols J).col i j) * Occup P A = 0 := by
  have hh : ¬ J.val ⊆ A := fun he =>
    ha.not_ge ((mem_powersetCard.mp J.property).2.ge.trans (card_le_card he))
  rw [occup_sum_mul hp,(h.tests.cols J).off i j A hh,Complex.ofReal_zero,zero_smul]

theorem select_low_rare (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (hl : l < K/3)
    (S : Sx) (i : Fin (h.main.n S + 1)) :
    OccupSum P (h.main.col S i) * RareProj P m l =
      if S.card ≤ l ∧ i.val = 0 then Occup P S else 0 := by
  rw [select_rare_sum hp ha,Matrix.mul_sum]
  have he (A : Sx) (hA : A ∈ univ.filter (fun B : Sx => B.card ≤ l)) :=
    select_low_main h hp A S ((mem_filter.mp hA).2.trans_lt hl) i
  rw [sum_congr rfl he]
  simp only [ite_and,sum_ite_eq,mem_filter,mem_univ,true_and]

theorem select_test_rare (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (hl : l < K)
    (J : CountBlock (Fin m) K) (i : CountIndex (countPairs J.val (K/3) g))
    (j : Fin ((h.tests.cols J).n i + 1)) :
    OccupSum P ((h.tests.cols J).col i j) * RareProj P m l = 0 := by
  rw [select_rare_sum hp ha,Matrix.mul_sum]
  exact sum_eq_zero fun A hA => select_low_test h hp A ((mem_filter.mp hA).2.trans_lt hl) J i j

end NoncommutingTargetRates
