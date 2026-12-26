import QuantumCommon.Control
import QuantumCommon.SpanConst
import QuantumCommon.MaskPrepareBase

/-! An isometric compression and embedding form a reversible pair
on any experiment supported on the chosen subspace. The complementary
channel branch is needed for trace preservation on the entire algebra. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I ι τ : Type} [Fintype I] [DecidableEq I]
    [Fintype ι] [DecidableEq ι]
    {A : τ → Sq I} {V : Matrix I ι ℂ}

theorem mean_embed_exact (hv : Vᴴ * V = 1) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∀ i, V * Vᴴ * A i = A i) :
    Exact (fun i => Vᴴ * A i * V) A := by
  have ht : ∑ _ : Fin 1, Vᴴ * V = 1 := by simp [hv]
  refine ⟨⟨⟨1, fun _ => V⟩,ht⟩,fun i => ?_⟩
  have he := congrArg Matrix.conjTranspose (hs i)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,(ha i).1.eq] at he
  change (∑ _ : Fin 1, V * (Vᴴ * A i * V) * Vᴴ) = A i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hs,Matrix.mul_assoc,he]

theorem mean_compress_exact [Nonempty ι] (hv : Vᴴ * V = 1)
    (hs : ∀ i, V * Vᴴ * A i = A i) :
    Exact A (fun i => Vᴴ * A i * V) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨G,_⟩ := constant_state_channel I _ (letter_state a)
  let F := 1 - V * Vᴴ
  let H : CPMap I ι := ⟨1,fun _ => Vᴴ⟩
  let K : CPMap I ι := ⟨G.krausLen,fun r => G.kraus r * F⟩
  have hf : Fᴴ * F = F := by
    unfold F
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one,sub_self,sub_zero]
  have g : K.krausSum = F := by
    calc
      _ = Fᴴ * (∑ r, (G.kraus r)ᴴ * G.kraus r) * F := by
        simp only [K,CPMap.krausSum,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = F := by rw [G.trace_preserving,Matrix.mul_one,hf]
  have h : H.krausSum + K.krausSum = 1 := by
    rw [g]
    simp [H,CPMap.krausSum,F]
  obtain ⟨T,ht⟩ := merge_cp_branches H K h
  refine ⟨T,fun i => ?_⟩
  have z : F * A i = 0 := by rw [show F = 1 - V*Vᴴ from rfl,Matrix.sub_mul,Matrix.one_mul,hs,sub_self]
  have hz : K.apply (A i) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    change G.kraus r * F * A i * _ = 0
    rw [Matrix.mul_assoc _ F,z,Matrix.mul_zero,Matrix.zero_mul]
  rw [ht,hz,add_zero]
  simp [H,CPMap.apply]

theorem mean_isometry_exact [Nonempty ι] (V : Matrix I ι ℂ)
    (ha : ∀ i, (A i).PosSemidef) (hv : Vᴴ * V = 1) (he : ∀ i, V * Vᴴ * A i = A i) :
    Exact A (fun i => Vᴴ * A i * V) ∧ Exact (fun i => Vᴴ * A i * V) A :=
  ⟨mean_compress_exact hv he,mean_embed_exact hv ha he⟩

end QuantumCommon