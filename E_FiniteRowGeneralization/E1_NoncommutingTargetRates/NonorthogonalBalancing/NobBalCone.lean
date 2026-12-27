import NobBalNorm

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def balCone (S : Submodule ℂ (Matrix Y X ℂ)) (M : Sq X) : Prop :=
  ∃ P : CPMap X Y, P.krausSum = M ∧ ∀ k, P.kraus k ∈ S

theorem bal_rows {I : Type} [Fintype I] {S : Submodule ℂ (Matrix Y X ℂ)}
    (K : I → Matrix Y X ℂ) (hK : ∀ i, K i ∈ S) :
    balCone S (∑ i, (K i)ᴴ * K i) := by
  let e := Fintype.equivFin I
  refine ⟨⟨_,fun i => K (e.symm i)⟩,?_,fun i => hK _⟩
  change ∑ i, (K (e.symm i))ᴴ * K (e.symm i) = _
  exact e.symm.sum_comp (fun i => (K i)ᴴ * K i)

theorem bal_sum {I : Type} [Fintype I] {S : Submodule ℂ (Matrix Y X ℂ)}
    {M : I → Sq X} (h : ∀ i, balCone S (M i)) : balCone S (∑ i, M i) := by
  choose P hP hp using h
  let K : (Σ i, Fin (P i).krausLen) → Matrix Y X ℂ :=
    fun t => (P t.1).kraus t.2
  have hK : ∀ t, K t ∈ S := fun t => hp t.1 t.2
  have e := bal_rows K hK
  rw [Fintype.sum_sigma] at e
  have g (i : I) : ∑ j : Fin (P i).krausLen, (K ⟨i,j⟩)ᴴ * K ⟨i,j⟩ = M i := hP i
  simp_rw [g] at e
  exact e

theorem bal_add {S : Submodule ℂ (Matrix Y X ℂ)} {M N : Sq X}
    (h : balCone S M) (g : balCone S N) : balCone S (M+N) := by
  let f : Unit ⊕ Unit → Sq X := Sum.elim (fun _ => M) (fun _ => N)
  have e : ∀ i, balCone S (f i) := by
    rintro (i|i)
    · exact h
    exact g
  simpa [Fintype.sum_sum_type,f] using bal_sum e

theorem bal_scale {S : Submodule ℂ (Matrix Y X ℂ)} {M : Sq X}
    (h : balCone S M) {r : ℝ} (hr : 0 ≤ r) : balCone S ((r:ℂ) • M) := by
  obtain ⟨P,rfl,hP⟩ := h
  have g := bal_rows (fun k => ((√r:ℝ):ℂ) • P.kraus k) (fun k => S.smul_mem _ (hP k))
  have e : ((√r:ℝ):ℂ) * (√r:ℝ) = (r:ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  simpa only [CPMap.krausSum,conjTranspose_smul,RCLike.star_def,Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul,smul_smul,e,Finset.smul_sum] using g

variable {I : Type} [Fintype I]

def balMix (A : Sq I) (P : I → Matrix Y X ℂ) (i : I) := ∑ j, A i j • P j

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem bal_mix_mem (S : Submodule ℂ (Matrix Y X ℂ)) (A : Sq I)
    (P : I → Matrix Y X ℂ) (hP : ∀ i, P i ∈ S) (i : I) :
    balMix A P i ∈ S := S.sum_mem (fun j _ => S.smul_mem _ (hP j))

def balPair (P Q : I → Matrix Y X ℂ) (A : Sq I) : Sq X :=
  ∑ i, ∑ j, A i j • ((P i)ᴴ * Q j)

omit [DecidableEq X] [Fintype X] [DecidableEq Y] in
theorem bal_pair_mix (P Q : I → Matrix Y X ℂ) (A : Sq I) :
    (∑ i, (P i)ᴴ * balMix A Q i) = balPair P Q A := by
  simp only [balMix,balPair,Matrix.mul_sum,Matrix.mul_smul]

omit [DecidableEq X] [Fintype X] [DecidableEq Y] in
theorem bal_mix_gram (P : I → Matrix Y X ℂ) (A : Sq I) :
    (∑ i, (balMix A P i)ᴴ * balMix A P i) = balPair P P (Aᴴ * A) := by
  simp only [balMix,balPair,Matrix.conjTranspose_sum,conjTranspose_smul]
  simp only [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_apply,
    conjTranspose_apply,Finset.sum_smul, mul_comm (A _ _) (star (A _ _))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

omit [DecidableEq X] [Fintype X] [DecidableEq Y] in
theorem bal_pair_one [DecidableEq I] (P : I → Matrix Y X ℂ) :
    balPair P P 1 = ∑ i, (P i)ᴴ * P i := by
  simp [balPair,Matrix.one_apply,ite_smul]

end NonorthogonalBalancing
