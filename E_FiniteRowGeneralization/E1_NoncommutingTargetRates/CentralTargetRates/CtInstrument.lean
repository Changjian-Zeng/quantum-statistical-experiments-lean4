import CtSelect

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}


variable {G U : Type} [Fintype G] [DecidableEq G] [Fintype U]

scoped notation "BackMap" => (fun {H K : Type} [Fintype H] [DecidableEq H] [Fintype K]
    [DecidableEq K] (P : CPMap H K) (E : Sq K) =>
    ∑ j, (CPMap.kraus P j)ᴴ * E * CPMap.kraus P j)

theorem back_one (P : CPMap I J) : BackMap P 1 = P.krausSum := by
  simp [CPMap.krausSum]

theorem back_sum (P : CPMap I J) (F : U → Sq J) :
    (∑ u, BackMap P (F u)) = BackMap P (∑ u, F u) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_comm

theorem chain_cp (P : CPMap I G) (Q : CPMap G J) :
    ∃ R : CPMap I J, R.krausSum = BackMap P Q.krausSum ∧
      ∀ A, R.apply A = Q.apply (P.apply A) := by
  let e := Fintype.equivFin (Fin P.krausLen × Fin Q.krausLen)
  refine ⟨⟨_,fun r => Q.kraus (e.symm r).2 * P.kraus (e.symm r).1⟩,?_,?_⟩
  · simp only [CPMap.krausSum]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,conjTranspose_mul,
      Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  intro A
  simp only [CPMap.apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact sum_comm

theorem chain_tp (P : CPMap I G) (Q : CPTPMap G J) :
    ∃ R : CPMap I J, R.krausSum = P.krausSum ∧
      ∀ A, R.apply A = Q.apply (P.apply A) := by
  obtain ⟨R,hR,h⟩ := chain_cp P Q.toCPMap
  rw [show Q.toCPMap.krausSum = 1 from Q.trace_preserving,back_one] at hR
  exact ⟨R,hR,h⟩

theorem instrument_exact (P : U → CPMap I J) (hp : ∑ u, (P u).krausSum = 1)
    (X : T → Sq I) :
    Exact X (fun i => ∑ u, (P u).apply (X i)) := by
  obtain ⟨Q,hQ,h⟩ := trim_gather P
  exact ⟨⟨Q,hQ.trans hp⟩,fun i => h _⟩

theorem channel_branches (P : U → CPMap I G) (hp : ∑ u, (P u).krausSum = 1)
    (X : T → Sq I) (Z : T → U → Sq J)
    (h : ∀ u, Exact (fun i => (P u).apply (X i)) (fun i => Z i u)) :
    Exact X (fun i => ∑ u, Z i u) := by
  choose Q hQ using h
  choose R hr ha using fun u => chain_tp (P u) (Q u)
  have ht := instrument_exact R (by simp_rw [hr,hp]) X
  simp_rw [ha,hQ] at ht
  exact ht

end CentralTargetRates
