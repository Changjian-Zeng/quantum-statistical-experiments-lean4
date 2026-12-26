import RowRaw

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

def prior (A B : ArrayTable X) := kernel B.row A.row

variable {A B C D : ArrayTable X}

theorem relabel (e : A.I ≃ B.I) (h : ∀ t i, A.row t i = B.row t (e i)) :
    prior A B := by
  refine ⟨fun i j => if e i = j then 1 else 0,fun i j => by dsimp; split <;> simp,?_,?_⟩
  · intro j
    simp [← Equiv.eq_symm_apply]
  intro t i
  simp [h]

theorem refl (A : ArrayTable X) : prior A A := relabel (Equiv.refl _) fun _ _ => rfl

theorem trans (a : prior A B) (b : prior B C) : prior A C := by
  obtain ⟨F,hF,nF,rF⟩ := a
  obtain ⟨G,hG,nG,rG⟩ := b
  refine ⟨fun i k => ∑ j, F i j * G j k,
    fun i k => Finset.sum_nonneg fun j _ => mul_nonneg (hF _ _) (hG _ _),?_,?_⟩
  · intro k
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,nF,one_mul,nG]
  intro t i
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,rG,rF]

theorem prior_sum (a : prior A B) (b : prior C D) : prior (stack A C) (stack B D) := by
  obtain ⟨F,hF,nF,rF⟩ := a
  obtain ⟨G,hG,nG,rG⟩ := b
  let K : A.I ⊕ C.I → B.I ⊕ D.I → ℝ :=
    Sum.elim (fun i => Sum.elim (F i) (fun _ => 0)) (fun j => Sum.elim (fun _ => 0) (G j))
  refine ⟨K,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [K,hF,hG]
  · intro j
    change ∑ i : A.I ⊕ C.I, K i j = 1
    cases j <;> simp [Fintype.sum_sum_type,K,nF,nG]
  intro t i
  change ∑ j : B.I ⊕ D.I, K i j * Sum.elim (B.row t) (D.row t) j =
      Sum.elim (A.row t) (C.row t) i
  cases i <;> simp [Fintype.sum_sum_type,K,rF,rG]

theorem prior_prod (a : prior A B) (b : prior C D) : prior (join A C) (join B D) := by
  obtain ⟨F,hF,nF,rF⟩ := a
  obtain ⟨G,hG,nG,rG⟩ := b
  refine ⟨fun i j => F i.1 j.1 * G i.2 j.2,fun i j => mul_nonneg (hF _ _) (hG _ _),?_,?_⟩
  · intro j
    change ∑ i : A.I × C.I, F i.1 j.1 * G i.2 j.2 = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,nG,mul_one,nF]
  intro t i
  change ∑ j : B.I × D.I, F i.1 j.1 * G i.2 j.2 * (B.row t j.1 * D.row t j.2) =
    A.row t i.1 * C.row t i.2
  rw [Fintype.sum_prod_type,← rF,← rG,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm _ _ _ _

theorem mass_eq (h : prior A B) (i : T) : mass A i = mass B i := by
  obtain ⟨F,_,nF,rF⟩ := h
  unfold mass
  simp_rw [← rF i]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,nF,one_mul]

theorem prior_normal (h : prior A B) : weaker (normal A) (normal B) := by
  have hm := mass_eq h
  obtain ⟨F,p,n,r⟩ := h
  refine ⟨F,p,n,fun t i => ?_⟩
  change A.I at i
  change ∑ j, F i j * (B.row t j / mass B t) = A.row t i / mass A t
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,r,hm]

end RowCompare

#print axioms RowCompare.prior
#print axioms RowCompare.relabel
#print axioms RowCompare.refl
#print axioms RowCompare.trans
#print axioms RowCompare.prior_sum
#print axioms RowCompare.prior_prod
#print axioms RowCompare.mass_eq
#print axioms RowCompare.prior_normal
