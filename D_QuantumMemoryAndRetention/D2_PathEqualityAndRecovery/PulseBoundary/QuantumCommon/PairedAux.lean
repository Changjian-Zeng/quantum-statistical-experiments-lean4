import QuantumCommon.PairedPeak
import QuantumCommon.PairedSupports

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

theorem pair_auxiliary [NeZero d] (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ U H : Fin 2 → Matrix (Fin d) (Fin m) ℂ,
    ∃ R : Fin 2 → Matrix (Fin d) (Fin d) ℂ, ∃ c : ℂ, ∃ B : Matrix (Fin d) (Fin d) ℂ,
      layerSupport D R ∧ (∀ i, D i * H i = U i) ∧ (U 0)ᴴ * U 0 = 1 ∧ R 1 * U 0 = U 1 ∧
      c ≠ 0 ∧ R 0 * R 1 * R 0 = c • B ∧ capturesTop B (U 0 * (U 0)ᴴ) ∧ B * U 0 = U 0 := by
  obtain ⟨R,hr⟩ := layer_support_pair D hd
  obtain ⟨ha,hne⟩ := layer_overlap (fun i => (hd i).isHermitian) hr hn
  obtain ⟨m,hm,V,c,B,hv,hc,hg,hb,he⟩ := positive_peak ha hne
  have ht : R 0 * (c • V) = c • V := by
    have h : R 0 * R 1 * R 0 * V = c • V := by rw [hg,Matrix.smul_mul,he]
    rw [← h]
    simp only [← Matrix.mul_assoc, layer_idem (hr 0).2.1 (hr 0).2.2]
  rw [Matrix.mul_smul] at ht
  have hv0 : R 0 * V = V := smul_right_injective _ hc ht
  choose L hL using fun i => (hr i).2.2
  refine ⟨m,hm,![V,R 1 * V],fun i => L i * V,R,c,B,hr,?_,hv,rfl,hc,hg,hb,he⟩
  intro i
  rw [← Matrix.mul_assoc,hL]
  fin_cases i
  · exact hv0
  · rfl

theorem layer_complement (hp : P.IsHermitian) (he : P * P = P) : (1-P).PosSemidef := by
  have hh : (1-P)ᴴ * (1-P) = 1-P := by
    rw [conjTranspose_sub,conjTranspose_one,hp.eq,sub_mul,one_mul,mul_sub,mul_one,he,
      sub_self,sub_zero]
  exact hh ▸ (posSemidef_conjTranspose_mul_self (1-P))

theorem layer_intersection {r : ℕ}
    {Y P : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) (Fin r) ℂ}
    (hs : layerSupport Y P)
    (hw : ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x) :
    capturesTop (P 0 * P 1 * P 0) (V * Vᴴ) := by
  have hp (i) := layer_idem (hs i).2.1 (hs i).2.2
  have ht (i) := layer_complement (hs i).1 (hp i)
  have hb := (ht 1).conjTranspose_mul_mul_same (P 0)
  rw [(hs 0).1.eq] at hb
  have he : 1 - P 0 * P 1 * P 0 = (1 - P 0) + P 0 * (1 - P 1) * P 0 := by
    rw [mul_sub,mul_one,sub_mul,hp];abel
  refine ⟨?_,he.symm ▸ (ht 0).add hb,?_⟩
  · have h := posSemidef_conjTranspose_mul_self (P 1 * P 0)
    rwa [conjTranspose_mul,(hs 0).1.eq,(hs 1).1.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (P 1) (P 1),hp] at h
  intro x hx
  have hz : (1 - P 0 * P 1 * P 0) *ᵥ x = 0 := by rw [sub_mulVec,one_mulVec,hx,sub_self]
  rw [he] at hz
  have h0 := top_add_kill (ht 0) hb hz
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at h0
  have h1 : P 1 *ᵥ x = x := by
    rw [add_comm] at hz
    have hb' := top_add_kill hb (ht 0) hz
    rw [Matrix.mul_assoc,← mulVec_mulVec, ← mulVec_mulVec,← h0] at hb'
    have hq : star x ⬝ᵥ ((1 - P 1) *ᵥ x) = 0 := by
      calc
        _ = star x ⬝ᵥ (P 0 *ᵥ ((1 - P 1) *ᵥ x)) := by
          conv_rhs => rhs; lhs; rw [← (hs 0).1.eq]
          rw [dotProduct_mulVec _ (Matrix.conjTranspose _),vecMul_conjTranspose,star_star,← h0]
        _ = 0 := by rw [hb',dotProduct_zero]
    have hq' := (ht 1).dotProduct_mulVec_zero_iff.mp hq
    rw [sub_mulVec,one_mulVec,sub_eq_zero] at hq'
    exact hq'.symm
  rw [← mulVec_mulVec]
  apply hw
  intro i
  obtain ⟨M,hm⟩ := (hs i).2.2
  refine ⟨M *ᵥ x,?_⟩
  rw [mulVec_mulVec,hm]
  fin_cases i
  · exact h0.symm
  · exact h1

end QuantumCommon
