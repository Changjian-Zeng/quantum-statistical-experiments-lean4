import QuantumCommon.FcPowBase

/-! The unmarked subspace in the original word basis. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {n : ℕ}

/-- Include all unmarked words without measuring their letters. -/
def fcPowWord (x : Fin n → I) : Fin n → I ⊕ Fin 2 :=
  fun t => Sum.inl (x t)

/-- Return a flag present in the word whenever one is present. -/
def fcPowLabel (x : Fin n → I ⊕ Fin 2) : Fin 2 :=
  if ∃ t, x t = Sum.inr 0 then 0 else 1

omit [Fintype I] [DecidableEq I] in
theorem fcPowWord_inj : Function.Injective (fcPowWord (I := I) (n := n)) := by
  intro x y h
  exact funext fun t => Sum.inl.inj (congrFun h t)

omit [Fintype I] in
theorem fcPowLabel_mem (x : Fin n → I ⊕ Fin 2) (hx : x ∉ Set.range fcPowWord) :
    ∃ t, x t = Sum.inr (fcPowLabel x) := by
  unfold fcPowLabel
  split
  · assumption
  · rename_i h
    by_contra h'
    apply hx
    have hl (t : Fin n) : ∃ j : I, x t = Sum.inl j := by
      cases e : x t with
      | inl j => exact ⟨j,rfl⟩
      | inr k =>
        fin_cases k
        · exact False.elim (h ⟨t,e⟩)
        · exact False.elim (h' ⟨t,e⟩)
    choose y hy using hl
    exact ⟨y,funext fun t => (hy t).symm⟩

def fcPowV (I : Type) [DecidableEq I] (n : ℕ) :
    Matrix (Fin n → I ⊕ Fin 2) (Fin n → I) ℂ :=
  Matrix.of fun x y => if x = fcPowWord y then 1 else 0

theorem fcPowV_iso : (fcPowV I n)ᴴ * fcPowV I n = 1 := by
  ext x y
  simp [Matrix.mul_apply,fcPowV,Matrix.one_apply,fcPowWord_inj.eq_iff,show y = x ↔ x = y from eq_comm]

variable (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2) (n : ℕ)

omit [Fintype I] [DecidableEq I] in
theorem fcPow_unmarked (x y : Fin n → I) :
    tensorPowerMat (fcRows X p i) n (fcPowWord x) (fcPowWord y) =
      (((p i ^ n : ℝ) : ℂ) • tensorPowerMat (X i) n) x y := by
  simp [tensorPowerMat_apply,fcRows,fcPowWord,Finset.prod_mul_distrib]

omit [Fintype I] in
theorem fcPow_marked (x : Fin n → I ⊕ Fin 2) (hx : x ∉ Set.range fcPowWord)
    (y : Fin n → I) :
    tensorPowerMat (fcRows X p i) n x (fcPowWord y) = 0 := by
  obtain ⟨t,ht⟩ := fcPowLabel_mem x hx
  rw [tensorPowerMat_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht,fcRows,fcPowWord])

theorem fcPow_intertwine :
    tensorPowerMat (fcRows X p i) n * fcPowV I n =
      fcPowV I n * (((p i ^ n : ℝ) : ℂ) • tensorPowerMat (X i) n) := by
  ext x y
  by_cases hx : x ∈ Set.range fcPowWord
  · obtain ⟨a,rfl⟩ := hx
    simp [Matrix.mul_apply,fcPowV,ite_mul,mul_ite,fcPowWord_inj.eq_iff,fcPow_unmarked]
  · have hn (a : Fin n → I) : x ≠ fcPowWord a := fun e => hx ⟨a,e.symm⟩
    have hz := fcPow_marked X p i n x hx y
    simp [Matrix.mul_apply,fcPowV,mul_ite,hn,hz]

theorem fcPow_wrong (x : Fin n → I ⊕ Fin 2) (hi : fcPowLabel x ≠ i) :
    (tensorPowerMat (fcRows X p i) n -
      fcPowV I n * (((p i ^ n : ℝ) : ℂ) • tensorPowerMat (X i) n) * (fcPowV I n)ᴴ)
      x x = 0 := by
  rw [← fcPow_intertwine,Matrix.sub_apply]
  by_cases hx : x ∈ Set.range fcPowWord
  · obtain ⟨a,rfl⟩ := hx
    simp [Matrix.mul_apply,fcPowV,mul_ite,fcPowWord_inj.eq_iff]
  · have hn (a : Fin n → I) : x ≠ fcPowWord a := fun e => hx ⟨a,e.symm⟩
    obtain ⟨t,ht⟩ := fcPowLabel_mem x hx
    have hz : tensorPowerMat (fcRows X p i) n x x = 0 := by
      rw [tensorPowerMat_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ t)
        (by simp [ht,fcRows,Ne.symm hi])
    simp [Matrix.mul_apply,fcPowV,hn,hz]

end QuantumCommon
