import FcbRestricted
import FcbJoint.OrbitUpper
import QuantumCommon.Classical

namespace FixedCatalystBridge
open Matrix QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped ComplexOrder MatrixOrder

def pauliA (u : ℂ) (i : Fin 2) : Sq (Fin 2) :=
  diagonal (fun j => if i = j then 1-u else u)

def pauliB (u : ℂ) (i : Fin 2) : Sq (Fin 2) :=
  if i = 0 then pauliA u 0 else !![u+u,u;u,u+u]

theorem pauli_a_state (i : Fin 2) : IsFaithfulState (pauliA (1/4) i) := by
  constructor
  · apply posDef_diagonal_iff.mpr
    intro j
    split <;> norm_num
  fin_cases i <;> norm_num [pauliA,trace_diagonal,Fin.sum_univ_two]

theorem pauli_b_state (i : Fin 2) : IsFaithfulState (pauliB (1/4) i) := by
  fin_cases i
  · exact pauli_a_state 0
  have eq : pauliB (1/4) 1 = (1/4 : ℂ) • (1 : Sq (Fin 2)) +
      vecMulVec (fun _ => (1/2 : ℂ)) (star (fun _ => (1/2 : ℂ))) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliB,one_apply,vecMulVec]
  change IsFaithfulState (pauliB (1/4) 1)
  refine ⟨?_,by norm_num [pauliB,trace,Fin.sum_univ_two]⟩
  rw [eq]
  exact (PosDef.one.smul (by norm_num : (0:ℂ) < 1/4)).add_posSemidef
    (posSemidef_vecMulVec_self_star _)

theorem pauli_noncommute :
    pauliB (1/4) 0 * pauliB (1/4) 1 ≠ pauliB (1/4) 1 * pauliB (1/4) 0 := by
  intro e
  have h := congrArg (fun M : Sq (Fin 2) => M 0 1) e
  norm_num [pauliB,pauliA,mul_apply,Fin.sum_univ_two] at h

theorem self_peak {X : Fin 2 → Sq (Fin 2)} (hx : ∀ i, IsFaithfulState (X i))
    (hne : X 0 ≠ X 1) : Peak (plainBlocks X X) 1 1 := by
  have q (i) := (hx i).isQuantumState
  have lo : 0 < rootFidelity (X 0) (X 1) := by
    apply mean_fid_positive (q 0).1 (q 1).1
    intro h
    have eq := (hx 0).1.isUnit.mul_left_cancel (h.trans (Matrix.mul_zero _).symm)
    have t := (hx 1).2
    rw [eq,trace_zero] at t
    exact zero_ne_one t
  have hi : rootFidelity (X 0) (X 1) < 1 :=
    lt_of_not_ge fun h => hne (row_fidelity_equal (q 0) (q 1) h)
  refine ⟨one_pos,one_pos,exact_id _,?_⟩
  rintro n m ⟨Φ,hΦ⟩
  have g := rootFidelity_cptp_mono Φ (tensorPowerMat_posSemidef (q 0).1 n)
    (tensorPowerMat_posSemidef (q 1).1 n)
  dsimp only at hΦ
  rw [hΦ 0,hΦ 1,mean_fid_power (q 0).1 (q 1).1,mean_fid_power (q 0).1 (q 1).1] at g
  simpa only [one_mul] using (pow_le_pow_iff_right_of_lt_one₀ lo hi).mp g

def SelfLaw (X : Fin 2 → Sq (Fin 2)) : Prop :=
  ∀ n m, (plainBlocks X X n m ↔ m ≤ n) ∧
    (commonCatalyticBlocks X X n m ↔ m ≤ n) ∧ (preparedBlocks X X n m ↔ m ≤ n)

theorem self_tables {X : Fin 2 → Sq (Fin 2)} (hx : ∀ i, IsFaithfulState (X i))
    (hne : X 0 ≠ X 1) : SelfLaw X := by
  have q (i) := (hx i).isQuantumState
  have h := self_peak hx hne
  have cut {n m} (hl : m ≤ n) : plainBlocks X X n m :=
    discard_power X (fun i => (hx i).2) hl
  have lim {G : Type} [Fintype G] [DecidableEq G] {K : Fin 2 → Sq G}
      (ok : Allowed X K) {n m} (ht : fixedBlocks X X K n m) : m ≤ n := by
    simpa using (allowed_peak q q h ok).2.2.2 n m ht
  intro n m
  refine ⟨⟨fun f => by simpa using h.2.2.2 n m f,cut⟩,
    ⟨?_,fun g => ordinary_to_common (cut g)⟩,⟨?_,?_⟩⟩
  · rintro ⟨G,_,_,K,hk,sk,f⟩
    exact lim (K := K) ⟨hk,Or.inr sk⟩ f
  · rintro ⟨G,_,_,K,hk,pk,f⟩
    exact lim (K := K) ⟨hk,Or.inl pk⟩ f
  intro hl
  let K := fun i => tensorPowerMat (X i) 0
  exact ⟨_,inferInstance,inferInstance,K,fun i => tensorPowerMat_isQuantumState (q i) _,
    ⟨1,one_pos,discard_power X (fun i => (hx i).2) (Nat.zero_le 1)⟩,exact_kron (cut hl) (exact_id K)⟩

end FixedCatalystBridge
