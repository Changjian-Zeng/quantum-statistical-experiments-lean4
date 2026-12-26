import QuantumSpectral.UniformLocalAuxiliary
import QuantumSpectral.UniformInterval

namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

private theorem unequal_products (X P Q : Space 2) (tx : X.trace = 1)
    (xx : X*X = X) (ne : P*Q ≠ Q*P) :
    matTensor X P * matTensor X Q ≠ matTensor X Q * matTensor X P := by
  rw [matTensor_mul,matTensor_mul,xx]
  intro e
  apply ne
  ext i j
  have h (a : Fin 2) := congrArg (fun M : Space (2*2) =>
    M (finProdFinEquiv (a,i)) (finProdFinEquiv (a,j))) e
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => h a)
  simp only [matTensor_apply,Equiv.symm_apply_apply,← Finset.sum_mul] at eq
  change X.trace * (P*Q) i j = X.trace * (Q*P) i j at eq
  rwa [tx,one_mul,one_mul] at eq

private theorem two_covers (X P Q : Space 2) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : P.trace = 1) (tq : Q.trace = 1) :
    AuxiliaryCover {X} {matTensor X P, matTensor X Q} P := by
  constructor
  · intro Z h
    rcases h with rfl | h
    · exact ⟨X,rfl,P,hp,tp,rfl⟩
    · exact ⟨X,rfl,Q,hq,tq,h⟩
  · intro A h
    rw [mem_singleton_iff.mp h]
    exact mem_insert _ _

/-- Two qubit signals with overlap one half. The two extended families
are both noncommutative and all four states have unit trace. -/
theorem noncommuting_auxiliary_example :
    ∃ P Q : Space 2, P.PosSemidef ∧ Q.PosSemidef ∧ P.trace = 1 ∧ Q.trace = 1 ∧
      (P*Q).trace = 1/2 ∧
      ∃ U V : Set (Space (2*2)),
        (∀ Z ∈ U ∪ V, Z.PosSemidef ∧ Z.trace = 1) ∧
        (∃ A ∈ U, ∃ B ∈ U, A * B ≠ B * A) ∧
        (∃ A ∈ V, ∃ B ∈ V, A * B ≠ B * A) ∧
        ∀ d r : ℝ, ∀ n : ℕ, blockLoss U V d r n = blockLoss {P} {Q} d r n := by
  obtain ⟨P,Q,hp,hq,h,tp,tq,pp,qq,c⟩ := auxiliary_projectors
  have u := two_covers P P Q hp.1 hq.1 tp tq
  have v := two_covers Q P Q hp.1 hq.1 tp tq
  refine ⟨P,Q,hp.1,hq.1,tp,tq,c,_,_,?_,
    ⟨_,mem_insert _ _,_,mem_insert_of_mem _ (mem_singleton _),unequal_products P P Q tp pp h⟩,
    ⟨_,mem_insert _ _,_,mem_insert_of_mem _ (mem_singleton _),unequal_products Q P Q tq qq h⟩,
    blockLoss_auxiliary hp.1 tp u v⟩
  have tr (A B : Space 2) (ha : A.trace = 1) (hb : B.trace = 1) : (matTensor A B).trace = 1 := by
    rw [matTensor_trace,ha,hb,mul_one]
  intro Z hz
  simp only [mem_union,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with (rfl|rfl)|(rfl|rfl)
  all_goals
    exact ⟨tensor_pair_positive (by first | exact hp.1 | exact hq.1)
      (by first | exact hp.1 | exact hq.1), tr _ _ (by first | exact tp | exact tq) (by first | exact tp | exact tq)⟩

end QuantumSpectral

#print axioms QuantumSpectral.noncommuting_auxiliary_example
