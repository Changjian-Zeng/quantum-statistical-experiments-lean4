import LpiKillImage
import LpiReesIdeal

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates CongruentForms SupportCompletion
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem kill_entry (A : Sq (Fin n → D)) (ha : SlotSymm A)
    (K : Fin n → Sq D) (x y : Fin n → D) :
    (aeval (KillTest (KillSlot K x y)) (Symbolic A) : MvPolynomial (Fin n) ℂ).coeff (KillMask id) =
      ((KillPerms n).card : ℂ) * (A * SlotTensor K) x y := by
  rw [kill_identity A ha]
  congr 1
  rw [sum_eq_single x]
  · simp only [ite_true,Matrix.mul_apply,Matrix.of_apply]
  · intro a _ h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine sum_eq_zero fun b _ => ?_
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [hj]),mul_zero]
  simp

theorem kill_tensor {l : ℕ} (P : Sq D) (A : Sq (Fin n → D)) (ha : SlotSymm A)
    (h : Symbolic A ∈ (DefectIdeal P)^(l+1))
    (K : Fin n → Sq D) (s : Finset (Fin n)) (hs : s.card ≤ l)
    (hk : ∀ j ∉ s, P*K j = K j) : A * SlotTensor K = 0 := by
  ext x y
  let v := aeval (KillTest (KillSlot K x y)) (R := ℂ)
  have hv : v (Symbolic A) ∈ (Ideal.span (X '' (s : Set (Fin n))))^(l+1) := by
    apply Ideal.pow_right_mono (kill_map P K x y s hk)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem v h
  have hz : (v (Symbolic A)).coeff (KillMask id) = 0 := by
    by_contra hc
    have hl := rees_coordinates hv _ (mem_support_iff.mpr hc)
    simp only [kill_mask,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hl
    omega
  have ht : 0 < (KillPerms n).card := card_pos.mpr ⟨id,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [kill_entry A ha] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast ht.ne')

theorem symbol_kill {l : ℕ} (P : Sq D) (hp : P*P=P) (A : Sq (Fin n → D))
    (ha : SlotSymm A) (h : Symbolic A ∈ (DefectIdeal P)^(l+1)) :
    rareSpace P n l ≤ LinearMap.ker A.mulVecLin := by
  refine iSup_le fun s => iSup_le fun hs => ?_
  let K (j : Fin n) := if j ∈ s then (1:Sq D) else P
  have hk : A * SlotTensor K = 0 := kill_tensor P A ha h K s hs fun j hj => by
    simp only [K,ite_eq_right hj,hp]
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
      hk,Matrix.zero_mulVec]

end LocalPolynomialInterpolation
