import QuantumCommon.JdRepairColumn

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I O : Type} {δ : Fin 2 → Type} [∀ i, DecidableEq (δ i)]
    [Fintype I] [Fintype O] [∀ i, Fintype (δ i)]

def jdRepairEnd (δ : Fin 2 → Type) (i : Fin 2) : δ 0 × δ 1 → δ i :=
  Fin.cases (motive := fun k => δ 0 × δ 1 → δ k) Prod.fst
    (Fin.cases (motive := fun k : Fin 1 => δ 0 × δ 1 → δ k.succ) Prod.snd
      (fun k => Fin.elim0 k)) i

theorem jdRepair_cross (A : Matrix I (Σ i, δ i) ℂ) (U : Fin 2 → δ 0 × δ 1 → O → ℂ)
    (hc : ∀ e, star (U 0 e) ⬝ᵥ U 1 e = (Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩) :
    let L := jdRepairColumn (jdRepairEnd δ) U
    ∀ x y : Σ i, δ i, x.1 ≠ y.1 → (Aᴴ*A - ∑ e, (L e)ᴴ * L e) x y = 0 := by
  intro L
  let D := Aᴴ*A - ∑ e, (L e)ᴴ * L e
  have hh : Dᴴ = D := by
    simp [D,conjTranspose_sub,conjTranspose_sum]
  have he (s : δ 0) (t : δ 1) : D ⟨0,s⟩ ⟨1,t⟩ = 0 := by
    unfold D L
    rw [Matrix.sub_apply,Matrix.sum_apply,Finset.sum_eq_single (s,t)]
    · rw [jdRepair_colGram,ite_eq_left (show s = jdRepairEnd δ 0 (s,t) from rfl),
        ite_eq_left (show t = jdRepairEnd δ 1 (s,t) from rfl),hc,sub_self]
    · intro e _ h
      rw [jdRepair_colGram]
      change (if s = e.1 then if t = e.2 then _ else 0 else 0) = 0
      by_cases hs : s = e.1
      · rw [ite_eq_left hs,ite_eq_right (show t ≠ e.2 from fun ht => h (Prod.ext hs.symm ht.symm))]
      · rw [ite_eq_right hs]
    · simp
  rintro ⟨i,s⟩ ⟨j,t⟩ hij
  change D ⟨i,s⟩ ⟨j,t⟩ = 0
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact he _ _
  · rw [← hh,conjTranspose_apply]
    exact (congrArg star (he t s)).trans (star_zero ℂ)
  · exact (hij rfl).elim

end QuantumCommon
