import QuantumCommon.PowerFrame
import QuantumCommon.LoopWords

/-! The pair of identity-linked frames already forces dimension two. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

theorem power_pair_lower {k n : ℕ} (hn : 0 < n)
    (h : ∀ f : Fin 2 → Fin 4, ViaMemory k (fun i => tensorPowerMat (loopX (f i)) n)
      (fun i => tensorPowerMat (loopX (f i)) n)) : 2 ≤ k := by
  let f : Fin 2 → Fin 4 := ![0,1]
  let V := fun i => powerFrame n (f i)
  let Y := fun i => tensorPowerMat (loopX (f i)) n
  let d := (3 : ℂ)^n
  let x : (Fin n → Fin 2) → ℂ := 1
  let v := fun i => V i *ᵥ x
  have hd : d ≠ 0 := pow_ne_zero n (by norm_num : (3:ℂ) ≠ 0)
  have hd2 : d*d ≠ 1 := by
    have h' : (3:ℕ)^(n+n) ≠ 1 :=
      (one_lt_pow₀ (by decide : 1 < (3:ℕ)) (by omega : n+n ≠ 0)).ne'
    unfold d
    rw [← pow_add]
    exact_mod_cast h'
  have hg (i j : Fin 2) : (V i)ᴴ * V j =
      (if i = j then d else 1) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    unfold V
    rw [powerFrame_gram]
    fin_cases i <;> fin_cases j <;> simp [f,d,loopU,tensorPowerMat_one]
  have hn0 : v 0 ≠ 0 := by
    intro hv
    have ht : (V 0)ᴴ *ᵥ (V 0 *ᵥ x) = 0 := by
      change (V 0)ᴴ *ᵥ v 0 = 0
      rw [hv, mulVec_zero]
    rw [mulVec_mulVec,hg,ite_eq_left rfl,smul_mulVec,one_mulVec] at ht
    exact smul_ne_zero hd (show x ≠ 0 from one_ne_zero) ht
  obtain ⟨r,K,hs,hr,_,_,hc⟩ :=
    memory_projections Y (fun i => tensorPowerMat_posSemidef (loopX_psd (f i)) n) (h f)
  obtain ⟨t,ht⟩ : ∃ t, K t *ᵥ v 0 ≠ 0 := by
    by_contra! hz
    have he : (∑ j, K j) *ᵥ v 0 = 0 := by
      rw [sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => hz j
    rw [hs,one_mulVec] at he
    exact hn0 he
  let w := fun i => K t *ᵥ v i
  let T := fun i => V i * (V i)ᴴ
  have hw (i j : Fin 2) : T i *ᵥ w j = (if i = j then d else 1) • w i := by
    have hh : K t * T i = T i * K t := by
      have h' := hc t i
      unfold Y at h'
      rw [powerFrame_row,Matrix.mul_smul,Matrix.smul_mul] at h'
      exact smul_right_injective _ (pow_ne_zero n (inv_ne_zero (by norm_num : (6:ℂ) ≠ 0))) h'
    have ht' : T i *ᵥ v j = (if i = j then d else 1) • v i := by
      unfold T v
      rw [mulVec_mulVec, Matrix.mul_assoc, hg, Matrix.mul_smul,
        Matrix.mul_one, smul_mulVec]
    unfold w
    rw [mulVec_mulVec, ← hh, ← mulVec_mulVec, ht', mulVec_smul]
  have hw0 : w 0 ≠ 0 := ht
  have hw1 : w 1 ≠ 0 := by
    intro hz
    have ha := hw 0 1
    rw [hz, mulVec_zero, ite_eq_right (by decide : (0:Fin 2) ≠ 1),one_smul] at ha
    exact hw0 ha.symm
  have hi : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hz
    have hs' (i : Fin 2) (hn' : w i ≠ 0) : (∑ j, c j * (if i = j then d else 1)) = 0 := by
      have H := congrArg (T i).mulVecLin hz
      rw [map_sum,map_zero] at H
      simp only [map_smul,mulVecLin_apply,hw,smul_smul,← Finset.sum_smul] at H
      exact (smul_eq_zero.mp H).resolve_right hn'
    have h0 := hs' 0 hw0
    have h1 := hs' 1 hw1
    simp [Fin.sum_univ_two] at h0 h1
    have h2 : c 0 * (d*d-1) = 0 := by linear_combination d*h0 - h1
    have hc0 := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hd2)
    rw [hc0,zero_mul,zero_add] at h0
    intro j
    fin_cases j
    · exact hc0
    · exact h0
  let g : Fin 2 → LinearMap.range (K t).mulVecLin := fun i => ⟨w i,v i,rfl⟩
  have hg' : LinearIndependent ℂ g :=
    LinearIndependent.of_comp (LinearMap.range (K t).mulVecLin).subtype hi
  exact (show 2 ≤ (K t).rank from hg'.fintype_card_le_finrank).trans (hr t)

end QuantumCommon
