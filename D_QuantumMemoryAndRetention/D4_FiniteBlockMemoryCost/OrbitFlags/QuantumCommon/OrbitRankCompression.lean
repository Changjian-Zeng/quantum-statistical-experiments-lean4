import QuantumCat.IntertwiningChoi
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank-sensitive versions of the compression lemmas in QuantumCat.IntertwiningChoi.
We retain the same channels and track each Kraus matrix through every restriction.
No rank estimate on an arbitrary alternative realization is used. -/

namespace QuantumCat
open Matrix BigOperators Unitary
open scoped ComplexConjugate
set_option autoImplicit false

def BranchConvertible (k : ℕ) {h a b : ℕ} (X : Experiment h a) (Y : Experiment h b) : Prop :=
  ∃ Φ : CPTPMap a b, (∀ j, (Φ.K j).rank ≤ k) ∧ ∀ i, Φ.apply (X i) = Y i

lemma branch_rotateCatalyst_convertible {k h d₁ d₂ d_c : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} {K : Experiment h d_c}
    {U : Matrix (Fin d_c) (Fin d_c) ℂ} (hU_star : Uᴴ * U = 1) (hU_mul : U * Uᴴ = 1)
    (hconv : BranchConvertible k (X ⊗ₑ K) (Y ⊗ₑ K)) :
    BranchConvertible k (X ⊗ₑ rotateCatalyst K U) (Y ⊗ₑ rotateCatalyst K U) := by
  rcases hconv with ⟨Φ, hrank, hΦ⟩
  let Φ_in : CPTPMap (d₁ * d_c) (d₁ * d_c) :=
    { r := 1
      K := fun _ => (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ U
      trace_preserving := by
        rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
          matTensor_mul, Matrix.mul_one, hU_star, matTensor_one] }
  let Φ_out : CPTPMap (d₂ * d_c) (d₂ * d_c) :=
    { r := 1
      K := fun _ => (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ Uᴴ
      trace_preserving := by
        rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
          conjTranspose_conjTranspose, matTensor_mul, Matrix.mul_one, hU_mul, matTensor_one] }
  refine ⟨Φ_out.comp (Φ.comp Φ_in), ?_, fun l => ?_⟩
  · intro j
    apply le_trans (Matrix.rank_mul_le_right _ _)
    apply le_trans (Matrix.rank_mul_le_left _ _)
    exact hrank _
  dsimp only [expTensor] at hΦ ⊢
  rw [CPTPMap.comp_apply, CPTPMap.comp_apply]
  have hin : Φ_in.apply (X l ⊗ₘ rotateCatalyst K U l) = X l ⊗ₘ K l := by
    change ∑ _ : Fin 1,
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ U) * (X l ⊗ₘ (Uᴴ * K l * U)) *
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ U)ᴴ = X l ⊗ₘ K l
    rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
      matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    calc
      U * (Uᴴ * K l * U) * Uᴴ = (U * Uᴴ) * K l * (U * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = K l := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hin, hΦ l]
  change ∑ _ : Fin 1,
      ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ Uᴴ) * (Y l ⊗ₘ K l) *
        ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ Uᴴ)ᴴ = Y l ⊗ₘ (Uᴴ * K l * U)
  rw [Fin.sum_univ_one, matTensor_conjTranspose, conjTranspose_one,
    conjTranspose_conjTranspose, matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.mul_one]

lemma branch_compress_catalyst_to_joint_pd {k d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_c}
    (hX : IsFaithfulExperiment X) (hK : IsPairwiseNonOrthogonal K)
    (hconv : BranchConvertible k (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ∃ (d₁_c : ℕ) (K₁ : Experiment 2 d₁_c),
      0 < d₁_c ∧ d₁_c ≤ d_c ∧
      IsPairwiseNonOrthogonal K₁ ∧
      IsPD (K₁ 0 + K₁ 1) ∧
      BranchConvertible k (X ⊗ₑ K₁) (Y ⊗ₑ K₁) ∧
      (K 0 * K 1 = K 1 * K 0 → K₁ 0 * K₁ 1 = K₁ 1 * K₁ 0) := by
  have hsum_psd : IsPSD (K 0 + K 1) := (hK.2.1 0).1.add (hK.2.1 1).1
  let U : Matrix (Fin d_c) (Fin d_c) ℂ := hsum_psd.1.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self hsum_psd.1.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hsum_psd.1.eigenvectorUnitary
  let KR := rotateCatalyst K U
  have hKR_conv : BranchConvertible k (X ⊗ₑ KR) (Y ⊗ₑ KR) :=
    branch_rotateCatalyst_convertible hU_star hU_mul hconv
  let μ : Fin d_c → ℝ := hsum_psd.1.eigenvalues
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => eigenvalues_nonneg_of_isPSD hsum_psd j
  have hKR_sum : KR 0 + KR 1 = diagonal (fun j => (μ j : ℂ)) := by
    dsimp [KR, rotateCatalyst]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    have hspec : K 0 + K 1 = U * diagonal (fun j => (μ j : ℂ)) * Uᴴ :=
      (hermFuncCalc_id hsum_psd.1).symm
    rw [hspec]
    calc
      Uᴴ * (U * diagonal (fun j => (μ j : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun j => (μ j : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = diagonal (fun j => (μ j : ℂ)) := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hKR_valid : IsValidExperiment KR := by
    intro l
    refine ⟨by simpa [KR, rotateCatalyst] using (hK.2.1 l).1.conj Uᴴ, ?_⟩
    dsimp [KR, rotateCatalyst]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, (hK.2.1 l).2]
  let S := Finset.univ.filter (fun j : Fin d_c => 0 < μ j)
  have hS_pos : 0 < S.card := by
    have htr_sum : (Matrix.trace (KR 0 + KR 1)).re = 2 := by
      rw [trace_add, (hKR_valid 0).2, (hKR_valid 1).2]; norm_num
    rw [hKR_sum] at htr_sum
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re] at htr_sum
    by_contra hcard0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard0)
    have hall0 : ∀ j : Fin d_c, μ j = 0 := by
      intro j
      have hnot : ¬(0 < μ j) := by
        intro hp
        have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
        rw [hemp] at hm; exact Finset.notMem_empty j hm
      exact le_antisymm (not_lt.mp hnot) (hμ_nn j)
    simp [hall0] at htr_sum
  have hS_le : S.card ≤ d_c := by simpa using Finset.card_le_univ S
  let W := coordEmbed S
  let P := coordProj S
  have hWW : Wᴴ * W = 1 := coordEmbed_conjTranspose_mul S
  have hKR_zero : ∀ (l : Fin 2) (j : Fin d_c), j ∉ S → (KR l j j).re = 0 := by
    intro l j hj
    have hnot : ¬(0 < μ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have hμ0 : μ j = 0 := le_antisymm (not_lt.mp hnot) (hμ_nn j)
    have hsum_j := congrFun (congrFun hKR_sum j) j
    have hsum_re : (KR 0 j j).re + (KR 1 j j).re = 0 := by
      have h1 : KR 0 j j + KR 1 j j = 0 := by
        simpa [Matrix.add_apply, diagonal_apply_eq, hμ0] using hsum_j
      have h2 := congrArg Complex.re h1
      simpa [Complex.add_re] using h2
    have h0_nn := (hKR_valid 0).1.diag_re_nonneg j
    have h1_nn := (hKR_valid 1).1.diag_re_nonneg j
    fin_cases l
    · change (KR 0 j j).re = 0; linarith
    · change (KR 1 j j).re = 0; linarith
  have hKR_supp : ∀ l : Fin 2,
      P * KR l = KR l ∧ KR l * P = KR l ∧ W * (Wᴴ * KR l * W) * Wᴴ = KR l :=
    fun l => psd_supported_on_coordProj S (hKR_valid l).1 (hKR_zero l)
  rcases hKR_conv with ⟨Φ, hrank, hΦ⟩
  dsimp only [expTensor] at hΦ
  let K₁ : Experiment 2 S.card := fun l => Wᴴ * KR l * W
  have hK₁_psd : ∀ l : Fin 2, IsPSD (K₁ l) := fun l => by
    have h1 : Wᴴ * KR l * W = Wᴴ * KR l * (Wᴴ)ᴴ := by simp
    dsimp [K₁]; rw [h1]; exact (hKR_valid l).1.conj Wᴴ
  have hK₁_sum_pd : IsPD (K₁ 0 + K₁ 1) := by
    have hadd : K₁ 0 + K₁ 1 = Wᴴ * diagonal (fun j => (μ j : ℂ)) * W := by
      dsimp [K₁]; rw [← Matrix.add_mul, ← Matrix.mul_add, hKR_sum]
    rw [hadd]
    exact isPD_coordEmbed_compress_pos_diag S (fun j hj => (Finset.mem_filter.mp hj).2)
  have hJoint_pd : IsPD (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) := by
    have h0_psd : IsPSD (X 0 ⊗ₘ K₁ 0) := (hX 0).1.isPSD.matTensor (hK₁_psd 0)
    have h1_psd : IsPSD (X 1 ⊗ₘ K₁ 1) := (hX 1).1.isPSD.matTensor (hK₁_psd 1)
    refine ⟨(h0_psd.add h1_psd).1, fun v hv => ?_⟩
    rw [vecQuad_add, Complex.add_re]
    have hnn0 := h0_psd.2 v
    have hnn1 := h1_psd.2 v
    by_contra hnot_pos
    have hq0 : (vecQuad (X 0 ⊗ₘ K₁ 0) v).re = 0 := by linarith
    have hq1 : (vecQuad (X 1 ⊗ₘ K₁ 1) v).re = 0 := by linarith
    have hm0 := h0_psd.mulVec_zero_of_vecQuad_zero hq0
    have hm1 := h1_psd.mulVec_zero_of_vecQuad_zero hq1
    have h1K0 : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ K₁ 0) *ᵥ v = 0 := by
      have hmul := congrArg (((matInvPD (hX 0).1) ⊗ₘ (1 : Matrix (Fin S.card) (Fin S.card) ℂ)) *ᵥ ·) hm0
      rw [mulVec_zero, mulVec_mulVec, matTensor_mul, (matInvPD_mul (hX 0).1).2, Matrix.one_mul] at hmul
      exact hmul
    have h1K1 : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ K₁ 1) *ᵥ v = 0 := by
      have hmul := congrArg (((matInvPD (hX 1).1) ⊗ₘ (1 : Matrix (Fin S.card) (Fin S.card) ℂ)) *ᵥ ·) hm1
      rw [mulVec_zero, mulVec_mulVec, matTensor_mul, (matInvPD_mul (hX 1).1).2, Matrix.one_mul] at hmul
      exact hmul
    have h1Ksum : ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ (K₁ 0 + K₁ 1)) *ᵥ v = 0 := by
      rw [matTensor_add_right, add_mulVec, h1K0, h1K1, add_zero]
    have hpd_1K : IsPD ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ (K₁ 0 + K₁ 1)) :=
      (isPD_one d₁).matTensor hK₁_sum_pd
    have hpos := hpd_1K.2 v hv
    rw [vecQuad, h1Ksum, dotProduct_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let IW₁ := matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) W
  let IW₂ := matTensorRect (1 : Matrix (Fin d₂) (Fin d₂) ℂ) W
  let Q_out := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)
  have hP_props := coordProj_props S
  have hQ_herm : Q_outᴴ = Q_out := (isHermitian_matTensor isHermitian_one hP_props.2.2.1).eq
  have hQ_idem : Q_out * Q_out = Q_out := by
    dsimp [Q_out]; rw [matTensor_mul, Matrix.mul_one, hP_props.2.2.2.1]
  have hlift_l : ∀ l : Fin 2, IW₁ * (X l ⊗ₘ K₁ l) * IW₁ᴴ = X l ⊗ₘ KR l := by
    intro l
    dsimp [IW₁]
    rw [matTensor_eq_rect (X l) (K₁ l), matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one, (hKR_supp l).2.2]
    rfl
  have hvanish : ∀ k : Fin Φ.r, Q_out * Φ.K k * IW₁ = 0 := by
    have htr0 : Matrix.trace (Φ.apply (X 0 ⊗ₘ KR 0 + X 1 ⊗ₘ KR 1) * Q_out) = 0 := by
      rw [Φ.apply_add, hΦ 0, hΦ 1, Matrix.add_mul, trace_add]
      dsimp [Q_out]
      rw [matTensor_mul, matTensor_mul, matTensor_trace, matTensor_trace]
      have hKR0_1P : KR 0 * (1 - P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, (hKR_supp 0).2.1, sub_self]
      have hKR1_1P : KR 1 * (1 - P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, (hKR_supp 1).2.1, sub_self]
      simp [hKR0_1P, hKR1_1P]
    have hsum_tr : (∑ k : Fin Φ.r,
        (Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) *
          ((Q_out * Φ.K k * IW₁)ᴴ * (Q_out * Φ.K k * IW₁)))).re) = 0 := by
      have h1 : Matrix.trace (Φ.apply (X 0 ⊗ₘ KR 0 + X 1 ⊗ₘ KR 1) * Q_out) =
          ∑ k : Fin Φ.r,
            Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) *
              ((Q_out * Φ.K k * IW₁)ᴴ * (Q_out * Φ.K k * IW₁))) := by
        have hlift_sum : IW₁ * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * IW₁ᴴ = X 0 ⊗ₘ KR 0 + X 1 ⊗ₘ KR 1 := by
          rw [Matrix.mul_add, Matrix.add_mul, hlift_l 0, hlift_l 1]
        rw [← hlift_sum, CPTPMap.apply, Finset.sum_mul, trace_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_mul, conjTranspose_mul, hQ_herm]
        calc
          Matrix.trace (Φ.K k * (IW₁ * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * IW₁ᴴ) * (Φ.K k)ᴴ * Q_out)
              = Matrix.trace (((Φ.K k * IW₁) * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1)) * (IW₁ᴴ * (Φ.K k)ᴴ * Q_out)) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.trace ((IW₁ᴴ * (Φ.K k)ᴴ * Q_out) * ((Φ.K k * IW₁) * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1))) :=
                Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((IW₁ᴴ * (Φ.K k)ᴴ * (Q_out * Q_out) * (Φ.K k * IW₁)) * (X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1)) := by
                rw [hQ_idem]; simp [Matrix.mul_assoc]
          _ = Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * (IW₁ᴴ * ((Φ.K k)ᴴ * Q_out) * (Q_out * Φ.K k * IW₁))) := by
                rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
      have hre := congrArg Complex.re htr0
      rw [h1, Complex.re_sum, Complex.zero_re] at hre
      exact hre
    intro k
    let M_k := Q_out * Φ.K k * IW₁
    have hk_tr0 : (Matrix.trace ((X 0 ⊗ₘ K₁ 0 + X 1 ⊗ₘ K₁ 1) * (M_kᴴ * M_k))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        trace_mul_psd_re_nonneg hJoint_pd.isPSD
          (isPSD_conjTranspose_mul (Q_out * Φ.K j * IW₁))).mp hsum_tr k (Finset.mem_univ k)
    have hsq0 : M_kᴴ * M_k = 0 :=
      eq_zero_of_isPD_trace_mul_psd_re_zero hJoint_pd (isPSD_conjTranspose_mul M_k) hk_tr0
    ext a b
    by_contra hne
    have hcol : M_k *ᵥ Pi.single b 1 ≠ 0 := by
      intro hz
      have h1 := congrFun hz a
      have h2 : M_k a b = 0 := by simpa [mulVec_single_one] using h1
      exact hne h2
    have hq := vecQuad_conj M_kᴴ (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (Pi.single b 1)
    simp only [Matrix.mul_one, conjTranspose_conjTranspose, hsq0, vecQuad_zero] at hq
    have hpos : 0 < (vecQuad (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (M_k *ᵥ Pi.single b 1)).re :=
      (isPD_one _).2 _ hcol
    rw [← hq] at hpos
    simp at hpos
  -- Build compressed CPTP channel `Φ₁`:
  let Φ₁ : CPTPMap (d₁ * S.card) (d₂ * S.card) :=
    { r := Φ.r
      K := fun k => IW₂ᴴ * Φ.K k * IW₁
      trace_preserving := by
        have hIW₂_mul : IW₂ * IW₂ᴴ = (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P := by
          dsimp [IW₂, P]
          rw [← coordEmbed_mul_conjTranspose S, matTensorRect_conjTranspose, conjTranspose_one,
            matTensorRect_mul, Matrix.mul_one, matTensor_eq_rect]
        have hterm : ∀ k : Fin Φ.r,
            (IW₂ᴴ * Φ.K k * IW₁)ᴴ * (IW₂ᴴ * Φ.K k * IW₁) = IW₁ᴴ * ((Φ.K k)ᴴ * Φ.K k) * IW₁ := by
          intro k
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          have hP_K : ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P) * Φ.K k * IW₁ = Φ.K k * IW₁ := by
            have h0 := hvanish k
            dsimp [Q_out] at h0
            have hsplit : (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P) +
                (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P = 1 := by
              rw [← matTensor_add_right, sub_add_cancel, matTensor_one]
            calc
              ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P) * Φ.K k * IW₁
                  = ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P) +
                      (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P) * Φ.K k * IW₁ -
                    ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)) * Φ.K k * IW₁ := by
                      rw [Matrix.add_mul, Matrix.add_mul, add_sub_cancel_left]
              _ = Φ.K k * IW₁ := by rw [hsplit, Matrix.one_mul, h0, sub_zero]
          calc
            IW₁ᴴ * ((Φ.K k)ᴴ * IW₂) * (IW₂ᴴ * Φ.K k * IW₁)
                = IW₁ᴴ * (Φ.K k)ᴴ * ((IW₂ * IW₂ᴴ) * Φ.K k * IW₁) := by simp [Matrix.mul_assoc]
            _ = IW₁ᴴ * ((Φ.K k)ᴴ * Φ.K k) * IW₁ := by
                  rw [hIW₂_mul, hP_K]; simp [Matrix.mul_assoc]
        simp_rw [hterm]
        rw [rect_sum_sandwich, Φ.trace_preserving, Matrix.mul_one]
        dsimp [IW₁]
        rw [matTensorRect_conjTranspose, conjTranspose_one, matTensorRect_mul,
          Matrix.mul_one, hWW, ← matTensor_eq_rect, matTensor_one] }
  have hΦ₁_act : ∀ l : Fin 2, Φ₁.apply (X l ⊗ₘ K₁ l) = Y l ⊗ₘ K₁ l := by
    intro l
    change (∑ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ K₁ l) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ) = Y l ⊗ₘ K₁ l
    have hpull : (∑ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ K₁ l) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ) =
        IW₂ᴴ * Φ.apply (X l ⊗ₘ KR l) * IW₂ := by
      conv_rhs => unfold CPTPMap.apply
      rw [← rect_sum_sandwich]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ K₁ l) * (IW₁ᴴ * ((Φ.K k)ᴴ * IW₂))
            = IW₂ᴴ * (Φ.K k * (IW₁ * (X l ⊗ₘ K₁ l) * IW₁ᴴ) * (Φ.K k)ᴴ) * IW₂ := by
              simp [Matrix.mul_assoc]
        _ = IW₂ᴴ * (Φ.K k * (X l ⊗ₘ KR l) * (Φ.K k)ᴴ) * IW₂ := by rw [hlift_l l]
    rw [hpull, hΦ l]
    dsimp [IW₂, K₁]
    rw [matTensor_eq_rect (Y l) (KR l), matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  have hK₁_valid : IsValidExperiment K₁ := by
    intro l
    refine ⟨hK₁_psd l, ?_⟩
    dsimp [K₁]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, coordEmbed_mul_conjTranspose,
      (hKR_supp l).1, (hKR_valid l).2]
  have hK₁_nonorth : IsPairwiseNonOrthogonal K₁ := by
    refine ⟨hS_pos, hK₁_valid, fun i j => ?_⟩
    have htr_eq : Matrix.trace (K₁ i * K₁ j) = Matrix.trace (K i * K j) := by
      dsimp [K₁]
      calc
        Matrix.trace ((Wᴴ * KR i * W) * (Wᴴ * KR j * W))
            = Matrix.trace (((Wᴴ * KR i * W) * (Wᴴ * KR j)) * W) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (W * ((Wᴴ * KR i * W) * (Wᴴ * KR j))) := Matrix.trace_mul_comm _ W
        _ = Matrix.trace ((W * Wᴴ) * KR i * (W * Wᴴ) * KR j) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (KR i * KR j) := by
              rw [coordEmbed_mul_conjTranspose, (hKR_supp i).1, (hKR_supp i).2.1]
        _ = Matrix.trace (((Uᴴ * K i * U) * (Uᴴ * K j)) * U) := by
              dsimp [KR, rotateCatalyst]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (U * ((Uᴴ * K i * U) * (Uᴴ * K j))) := Matrix.trace_mul_comm _ U
        _ = Matrix.trace ((U * Uᴴ) * K i * (U * Uᴴ) * K j) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (K i * K j) := by
              rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    rw [htr_eq]
    exact hK.2.2 i j
  refine ⟨S.card, K₁, hS_pos, hS_le, hK₁_nonorth, hK₁_sum_pd, ⟨Φ₁, fun j =>
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hrank j)), hΦ₁_act⟩, ?_⟩
  intro hcomm
  have hKR_comm : KR 0 * KR 1 = KR 1 * KR 0 := by
    dsimp [KR, rotateCatalyst]
    calc
      (Uᴴ * K 0 * U) * (Uᴴ * K 1 * U)
          = Uᴴ * (K 0 * (U * Uᴴ) * K 1) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (K 0 * K 1) * U := by rw [hU_mul, Matrix.mul_one]
      _ = Uᴴ * (K 1 * K 0) * U := by rw [hcomm]
      _ = Uᴴ * (K 1 * (U * Uᴴ) * K 0) * U := by rw [hU_mul, Matrix.mul_one]
      _ = (Uᴴ * K 1 * U) * (Uᴴ * K 0 * U) := by simp [Matrix.mul_assoc]
  dsimp [K₁]
  calc
    (Wᴴ * KR 0 * W) * (Wᴴ * KR 1 * W)
        = Wᴴ * (KR 0 * (W * Wᴴ) * KR 1) * W := by simp [Matrix.mul_assoc]
    _ = Wᴴ * (KR 0 * KR 1) * W := by rw [coordEmbed_mul_conjTranspose, (hKR_supp 0).2.1]
    _ = Wᴴ * (KR 1 * KR 0) * W := by rw [hKR_comm]
    _ = Wᴴ * (KR 1 * (W * Wᴴ) * KR 0) * W := by rw [coordEmbed_mul_conjTranspose, (hKR_supp 1).2.1]
    _ = (Wᴴ * KR 1 * W) * (Wᴴ * KR 0 * W) := by simp [Matrix.mul_assoc]

set_option maxHeartbeats 600000 in
lemma branch_compress_catalyst_row0_to_pd {k d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_c}
    (hX : IsFaithfulExperiment X) (hY : ∀ l : Fin 2, Matrix.trace (Y l) = 1)
    (hK : IsPairwiseNonOrthogonal K) (hK_sum : IsPD (K 0 + K 1))
    (hconv : BranchConvertible k (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ∃ (d'_c : ℕ) (L : Experiment 2 d'_c),
      0 < d'_c ∧ d'_c ≤ d_c ∧
      IsPairwiseNonOrthogonal L ∧
      IsPD (L 0) ∧
      (IsPD (K 1) → IsPD (L 1)) ∧
      IsPD (L 0 + L 1) ∧
      BranchConvertible k (X ⊗ₑ L) (Y ⊗ₑ L) ∧
      (K 0 * K 1 = K 1 * K 0 → L 0 * L 1 = L 1 * L 0) := by
  have hK0_psd : IsPSD (K 0) := (hK.2.1 0).1
  let U : Matrix (Fin d_c) (Fin d_c) ℂ := hK0_psd.1.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK0_psd.1.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK0_psd.1.eigenvectorUnitary
  let KR := rotateCatalyst K U
  have hKR_conv : BranchConvertible k (X ⊗ₑ KR) (Y ⊗ₑ KR) :=
    branch_rotateCatalyst_convertible hU_star hU_mul hconv
  let eig₀ : Fin d_c → ℝ := hK0_psd.1.eigenvalues
  have heig_nn : ∀ j, 0 ≤ eig₀ j := fun j => eigenvalues_nonneg_of_isPSD hK0_psd j
  have hKR0_diag : KR 0 = diagonal (fun j => (eig₀ j : ℂ)) := by
    dsimp [KR, rotateCatalyst]
    have hspec : K 0 = U * diagonal (fun j => (eig₀ j : ℂ)) * Uᴴ := (hermFuncCalc_id hK0_psd.1).symm
    rw [hspec]
    calc
      Uᴴ * (U * diagonal (fun j => (eig₀ j : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun j => (eig₀ j : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = diagonal (fun j => (eig₀ j : ℂ)) := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hKR_valid : IsValidExperiment KR := by
    intro l
    refine ⟨by simpa [KR, rotateCatalyst] using (hK.2.1 l).1.conj Uᴴ, ?_⟩
    dsimp [KR, rotateCatalyst]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, (hK.2.1 l).2]
  have hKR_sum_pd : IsPD (KR 0 + KR 1) := by
    have heq : KR 0 + KR 1 = Uᴴ * (K 0 + K 1) * U := by
      dsimp [KR, rotateCatalyst]; rw [← Matrix.add_mul, ← Matrix.mul_add]
    rw [heq]
    refine ⟨by simpa using (hK_sum.isPSD.conj Uᴴ).1, fun v hv => ?_⟩
    have hc := vecQuad_conj Uᴴ (K 0 + K 1) v
    simp only [conjTranspose_conjTranspose] at hc
    rw [hc]
    apply hK_sum.2 (U *ᵥ v)
    intro hz
    apply hv
    calc
      v = (1 : Matrix (Fin d_c) (Fin d_c) ℂ) *ᵥ v := (one_mulVec v).symm
      _ = (Uᴴ * U) *ᵥ v := by rw [hU_star]
      _ = Uᴴ *ᵥ (U *ᵥ v) := (mulVec_mulVec v Uᴴ U).symm
      _ = 0 := by rw [hz, mulVec_zero]
  let S := Finset.univ.filter (fun j : Fin d_c => 0 < eig₀ j)
  have hS_pos : 0 < S.card := by
    have htr0 : (Matrix.trace (KR 0)).re = 1 := by rw [(hKR_valid 0).2]; norm_num
    rw [hKR0_diag] at htr0
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re] at htr0
    by_contra hcard0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard0)
    have hall0 : ∀ j : Fin d_c, eig₀ j = 0 := by
      intro j
      have hnot : ¬(0 < eig₀ j) := by
        intro hp
        have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
        rw [hemp] at hm; exact Finset.notMem_empty j hm
      exact le_antisymm (not_lt.mp hnot) (heig_nn j)
    simp [hall0] at htr0
  have hS_le : S.card ≤ d_c := by simpa using Finset.card_le_univ S
  let W := coordEmbed S
  let P := coordProj S
  have hP := coordProj_props S
  have hWW : Wᴴ * W = 1 := coordEmbed_conjTranspose_mul S
  have hKR0_zero : ∀ j : Fin d_c, j ∉ S → (KR 0 j j).re = 0 := by
    intro j hj
    have hnot : ¬(0 < eig₀ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have h0 : eig₀ j = 0 := le_antisymm (not_lt.mp hnot) (heig_nn j)
    simp [hKR0_diag, h0]
  have hKR0_supp := psd_supported_on_coordProj S (hKR_valid 0).1 hKR0_zero
  rcases hKR_conv with ⟨Φ, hrank, hΦ⟩
  dsimp only [expTensor] at hΦ
  -- Direction 1: `((1 ⊗ (1 - P)) Φ.K k (1 ⊗ P)) = 0` from row 0!
  have htr_row0 : Matrix.trace
      (Φ.apply (X 0 ⊗ₘ diagonal (fun j => (eig₀ j : ℂ))) *
        ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P))) = 0 := by
    rw [← hKR0_diag, hΦ 0, matTensor_mul, matTensor_trace]
    have h0 : KR 0 * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hKR0_supp.2.1, sub_self]
    rw [h0, trace_zero, mul_zero]
  have hI1 : ∀ k : Fin Φ.r,
      ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)) * Φ.K k *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ P) = 0 :=
    fun k => (kraus_vanish_outside_coordEmbed Φ (hX 0).1 heig_nn htr_row0 k).2
  -- Direction 2: Prove `Φ.dualApply (1 ⊗ P) = 1 ⊗ P` on the composite input space!
  let Q_in := (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ P
  let Q_out := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ P
  let Q_out_c := (1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₘ (1 - P)
  let B_op := Φ.dualApply Q_out
  have hQin_H : Q_in.IsHermitian := isHermitian_matTensor isHermitian_one hP.1
  have hQin_idem : Q_in * Q_in = Q_in := by
    dsimp [Q_in]; rw [matTensor_mul, Matrix.mul_one, hP.2.1]
  have hQout_psd : IsPSD Q_out := isPSD_one_matTensor hP.2.2.2.2.1
  have hQout_c_psd : IsPSD Q_out_c := isPSD_one_matTensor hP.2.2.2.2.2
  have hQout_c_H : Q_out_cᴴ = Q_out_c := hQout_c_psd.1.eq
  have hQout_c_idem : Q_out_c * Q_out_c = Q_out_c := by
    dsimp [Q_out_c]; rw [matTensor_mul, Matrix.mul_one, hP.2.2.2.1]
  have hQout_sum : Q_out + Q_out_c = 1 := by
    dsimp [Q_out, Q_out_c]; rw [← matTensor_add_right, add_sub_cancel, matTensor_one]
  have hB_psd : IsPSD B_op := Φ.dualApply_psd hQout_psd
  have h1B_eq : 1 - B_op = Φ.dualApply Q_out_c := by
    have hdual_sum : Φ.dualApply Q_out + Φ.dualApply Q_out_c = 1 := by
      calc
        Φ.dualApply Q_out + Φ.dualApply Q_out_c
            = Φ.dualApply (Q_out + Q_out_c) := by
              unfold CPTPMap.dualApply
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by
                rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = 1 := by rw [hQout_sum, Φ.dualApply_one]
    dsimp [B_op]; rw [← hdual_sum, add_sub_cancel_left]
  have h1B_Qin_zero : (1 - B_op) * Q_in = 0 := by
    rw [h1B_eq]
    unfold CPTPMap.dualApply
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      (Φ.K k)ᴴ * Q_out_c * Φ.K k * Q_in
          = (Φ.K k)ᴴ * (Q_out_c * Q_out_c) * Φ.K k * Q_in := by rw [hQout_c_idem]
      _ = ((Φ.K k)ᴴ * Q_out_c) * (Q_out_c * Φ.K k * Q_in) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hI1 k, Matrix.mul_zero]
  have hB_Qin : B_op * Q_in = Q_in := by
    have h := h1B_Qin_zero
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hQin_B : Q_in * B_op = Q_in := by
    have h := congrArg conjTranspose hB_Qin
    rw [conjTranspose_mul, hQin_H.eq, hB_psd.1.eq] at h
    exact h
  let D_op := B_op - Q_in
  have hD_pair := isPSD_sub_proj_of_comm hB_psd hQin_H hQin_idem hB_Qin hQin_B
  have hD_fact : D_op = (1 - Q_in) * B_op * (1 - Q_in) := hD_pair.1
  have hD_psd : IsPSD D_op := hD_pair.2
  have hQin_D : Q_in * D_op = 0 := by
    dsimp [D_op]
    rw [Matrix.mul_sub, hQin_B, hQin_idem, sub_self]
  -- Evaluate `Tr((X 1 ⊗ (KR 0 + KR 1)) * D_op) = 0`!
  have htr_D_zero : Matrix.trace ((X 1 ⊗ₘ (KR 0 + KR 1)) * D_op) = 0 := by
    rw [matTensor_add_right, Matrix.add_mul, trace_add]
    have hterm0 : (X 1 ⊗ₘ KR 0) * D_op = 0 := by
      have hX1_KR0 : (X 1 ⊗ₘ KR 0) * Q_in = X 1 ⊗ₘ KR 0 := by
        dsimp [Q_in]; rw [matTensor_mul, Matrix.mul_one, hKR0_supp.2.1]
      calc
        (X 1 ⊗ₘ KR 0) * D_op = ((X 1 ⊗ₘ KR 0) * Q_in) * D_op := by rw [hX1_KR0]
        _ = (X 1 ⊗ₘ KR 0) * (Q_in * D_op) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQin_D, Matrix.mul_zero]
    have hterm1 : Matrix.trace ((X 1 ⊗ₘ KR 1) * D_op) = 0 := by
      dsimp [D_op, B_op]
      rw [Matrix.mul_sub, trace_sub, ← Φ.trace_apply_mul (X 1 ⊗ₘ KR 1) Q_out, hΦ 1]
      dsimp [Q_out, Q_in]
      rw [matTensor_mul, matTensor_mul, matTensor_trace, matTensor_trace,
        Matrix.mul_one, Matrix.mul_one, hY 1, (hX 1).2, one_mul]
      exact sub_self _
    rw [hterm0, trace_zero, zero_add, hterm1]
  have hD_zero : D_op = 0 :=
    eq_zero_of_isPD_trace_mul_psd_re_zero
      ((hX 1).1.matTensor hKR_sum_pd) hD_psd (by rw [htr_D_zero]; simp)
  have hB_eq_Qin : B_op = Q_in := sub_eq_zero.mp hD_zero
  -- Deduce `Q_out * Φ.K k * (1 - Q_in) = 0` for every `k`!
  have hI2 : ∀ k : Fin Φ.r, Q_out * Φ.K k * (1 - Q_in) = 0 := by
    have hsum0 : (∑ k : Fin Φ.r,
        (Q_out * Φ.K k * (1 - Q_in))ᴴ * (Q_out * Φ.K k * (1 - Q_in))) = 0 := by
      have hQout_H : Q_outᴴ = Q_out := hQout_psd.1.eq
      have hQout_idem : Q_out * Q_out = Q_out := by
        dsimp [Q_out]; rw [matTensor_mul, Matrix.mul_one, hP.2.1]
      have h1Q_H : (1 - Q_in)ᴴ = 1 - Q_in := by
        rw [conjTranspose_sub, conjTranspose_one, hQin_H.eq]
      have hrew : ∀ k : Fin Φ.r,
          (Q_out * Φ.K k * (1 - Q_in))ᴴ * (Q_out * Φ.K k * (1 - Q_in)) =
          (1 - Q_in) * ((Φ.K k)ᴴ * Q_out * Φ.K k) * (1 - Q_in) := by
        intro k
        rw [conjTranspose_mul, conjTranspose_mul, h1Q_H, hQout_H]
        calc
          (1 - Q_in) * ((Φ.K k)ᴴ * Q_out) * (Q_out * Φ.K k * (1 - Q_in))
              = (1 - Q_in) * ((Φ.K k)ᴴ * (Q_out * Q_out) * Φ.K k) * (1 - Q_in) := by
                simp [Matrix.mul_assoc]
          _ = (1 - Q_in) * ((Φ.K k)ᴴ * Q_out * Φ.K k) * (1 - Q_in) := by rw [hQout_idem]
      simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum]
      change (1 - Q_in) * B_op * (1 - Q_in) = 0
      rw [← hD_fact, hD_zero]
    intro k
    let N_k := Q_out * Φ.K k * (1 - Q_in)
    have htr_sum : (∑ j : Fin Φ.r, (Matrix.trace ((Q_out * Φ.K j * (1 - Q_in))ᴴ *
        (Q_out * Φ.K j * (1 - Q_in)))).re) = 0 := by
      rw [← Complex.re_sum, ← trace_sum, hsum0, trace_zero, Complex.zero_re]
    have hk0 : (Matrix.trace (N_kᴴ * N_k)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        (isPSD_conjTranspose_mul (Q_out * Φ.K j * (1 - Q_in))).trace_re_nonneg).mp
        htr_sum k (Finset.mem_univ k)
    have hNk_sq : N_kᴴ * N_k = 0 := by
      have h1 : Matrix.trace (1 * (N_kᴴ * N_k)) = Matrix.trace (N_kᴴ * N_k) := by rw [Matrix.one_mul]
      exact eq_zero_of_isPD_trace_mul_psd_re_zero (isPD_one _) (isPSD_conjTranspose_mul N_k)
        (by rw [h1]; exact hk0)
    ext a b
    by_contra hne
    have hcol : N_k *ᵥ Pi.single b 1 ≠ 0 := by
      intro hz
      have h1 := congrFun hz a
      have h2 : N_k a b = 0 := by simpa [mulVec_single_one] using h1
      exact hne h2
    have hq := vecQuad_conj N_kᴴ (1 : Matrix (Fin (d₂ * d_c)) (Fin (d₂ * d_c)) ℂ) (Pi.single b 1)
    simp only [Matrix.mul_one, conjTranspose_conjTranspose, hNk_sq, vecQuad_zero] at hq
    have hpos := (isPD_one _).2 (N_k *ᵥ Pi.single b 1) hcol
    rw [← hq] at hpos; simp at hpos
  -- Exact intertwining `(1 ⊗ P) * Φ.K k = Φ.K k * (1 ⊗ P)`!
  have hIntertwine : ∀ k : Fin Φ.r, Q_out * Φ.K k = Φ.K k * Q_in := by
    intro k
    have h1 : Q_out * Φ.K k * Q_in = Φ.K k * Q_in := by
      have hz := hI1 k
      change Q_out_c * Φ.K k * Q_in = 0 at hz
      calc
        Q_out * Φ.K k * Q_in
            = (Q_out + Q_out_c) * Φ.K k * Q_in - Q_out_c * Φ.K k * Q_in := by
              rw [Matrix.add_mul, Matrix.add_mul, add_sub_cancel_right]
        _ = Φ.K k * Q_in := by rw [hQout_sum, Matrix.one_mul, hz, sub_zero]
    have h2 := hI2 k
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
    rw [h2, h1]
  -- Build compressed channel `Φ'` on `Fin (d₁ * S.card) → Fin (d₂ * S.card)`:
  let IW₁ := matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) W
  let IW₂ := matTensorRect (1 : Matrix (Fin d₂) (Fin d₂) ℂ) W
  have hIW₁_mul : IW₁ * IW₁ᴴ = Q_in := by
    dsimp [IW₁, Q_in, P]
    rw [← coordEmbed_mul_conjTranspose S, matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, Matrix.mul_one, matTensor_eq_rect]
  have hIW₂_mul : IW₂ * IW₂ᴴ = Q_out := by
    dsimp [IW₂, Q_out, P]
    rw [← coordEmbed_mul_conjTranspose S, matTensorRect_conjTranspose, conjTranspose_one,
      matTensorRect_mul, Matrix.mul_one, matTensor_eq_rect]
  let Φ' : CPTPMap (d₁ * S.card) (d₂ * S.card) :=
    { r := Φ.r
      K := fun k => IW₂ᴴ * Φ.K k * IW₁
      trace_preserving := by
        have hterm : ∀ k : Fin Φ.r,
            (IW₂ᴴ * Φ.K k * IW₁)ᴴ * (IW₂ᴴ * Φ.K k * IW₁) = IW₁ᴴ * ((Φ.K k)ᴴ * Q_out * Φ.K k) * IW₁ := by
          intro k
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          calc
            IW₁ᴴ * ((Φ.K k)ᴴ * IW₂) * (IW₂ᴴ * Φ.K k * IW₁)
                = IW₁ᴴ * ((Φ.K k)ᴴ * (IW₂ * IW₂ᴴ) * Φ.K k) * IW₁ := by simp [Matrix.mul_assoc]
            _ = IW₁ᴴ * ((Φ.K k)ᴴ * Q_out * Φ.K k) * IW₁ := by rw [hIW₂_mul]
        simp_rw [hterm]
        rw [rect_sum_sandwich]
        change IW₁ᴴ * B_op * IW₁ = 1
        rw [hB_eq_Qin, ← hIW₁_mul]
        have hIW₁_id : IW₁ᴴ * IW₁ = 1 := by
          dsimp [IW₁]
          rw [matTensorRect_conjTranspose, conjTranspose_one, matTensorRect_mul,
            Matrix.mul_one, hWW, ← matTensor_eq_rect, matTensor_one]
        calc
          IW₁ᴴ * (IW₁ * IW₁ᴴ) * IW₁ = (IW₁ᴴ * IW₁) * (IW₁ᴴ * IW₁) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hIW₁_id, Matrix.mul_one] }
  have hΦ'_sub : ∀ l : Fin 2,
      Φ'.apply (X l ⊗ₘ (Wᴴ * KR l * W)) = Y l ⊗ₘ (Wᴴ * KR l * W) := by
    intro l
    change (∑ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ (Wᴴ * KR l * W)) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ) =
      Y l ⊗ₘ (Wᴴ * KR l * W)
    have hlift : IW₁ * (X l ⊗ₘ (Wᴴ * KR l * W)) * IW₁ᴴ = Q_in * (X l ⊗ₘ KR l) * Q_in := by
      have hW_assoc : W * (Wᴴ * KR l * W) * Wᴴ = P * KR l * P := by
        dsimp [P, W]; rw [← coordEmbed_mul_conjTranspose S]; simp [Matrix.mul_assoc]
      dsimp [IW₁, Q_in]
      rw [matTensor_eq_rect (X l) (Wᴴ * KR l * W), matTensorRect_conjTranspose, conjTranspose_one,
        matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one, hW_assoc,
        matTensor_mul, matTensor_mul, Matrix.one_mul, Matrix.mul_one, matTensor_eq_rect]
    have hterm : ∀ k : Fin Φ.r,
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ (Wᴴ * KR l * W)) * (IW₂ᴴ * Φ.K k * IW₁)ᴴ =
        IW₂ᴴ * (Q_out * (Φ.K k * (X l ⊗ₘ KR l) * (Φ.K k)ᴴ) * Q_out) * IW₂ := by
      intro k
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      have hK_star_Q : Q_in * (Φ.K k)ᴴ = (Φ.K k)ᴴ * Q_out := by
        have h := congrArg conjTranspose (hIntertwine k)
        rw [conjTranspose_mul, conjTranspose_mul, hQout_psd.1.eq, hQin_H.eq] at h
        exact h.symm
      calc
        (IW₂ᴴ * Φ.K k * IW₁) * (X l ⊗ₘ (Wᴴ * KR l * W)) * (IW₁ᴴ * ((Φ.K k)ᴴ * IW₂))
            = IW₂ᴴ * (Φ.K k * (IW₁ * (X l ⊗ₘ (Wᴴ * KR l * W)) * IW₁ᴴ) * (Φ.K k)ᴴ) * IW₂ := by
              simp [Matrix.mul_assoc]
        _ = IW₂ᴴ * ((Φ.K k * Q_in) * (X l ⊗ₘ KR l) * (Q_in * (Φ.K k)ᴴ)) * IW₂ := by
              rw [hlift]; simp [Matrix.mul_assoc]
        _ = IW₂ᴴ * (Q_out * (Φ.K k * (X l ⊗ₘ KR l) * (Φ.K k)ᴴ) * Q_out) * IW₂ := by
              rw [← hIntertwine k, hK_star_Q]; simp [Matrix.mul_assoc]
    simp_rw [hterm]
    rw [rect_sum_sandwich, rect_sum_sandwich]
    change IW₂ᴴ * (Q_out * Φ.apply (X l ⊗ₘ KR l) * Q_out) * IW₂ = Y l ⊗ₘ (Wᴴ * KR l * W)
    rw [hΦ l, ← hIW₂_mul]
    have hIW₂_id : IW₂ᴴ * IW₂ = 1 := by
      dsimp [IW₂]
      rw [matTensorRect_conjTranspose, conjTranspose_one, matTensorRect_mul,
        Matrix.mul_one, hWW, ← matTensor_eq_rect, matTensor_one]
    calc
      IW₂ᴴ * ((IW₂ * IW₂ᴴ) * (Y l ⊗ₘ KR l) * (IW₂ * IW₂ᴴ)) * IW₂
          = (IW₂ᴴ * IW₂) * (IW₂ᴴ * (Y l ⊗ₘ KR l) * IW₂) * (IW₂ᴴ * IW₂) := by simp [Matrix.mul_assoc]
      _ = IW₂ᴴ * (Y l ⊗ₘ KR l) * IW₂ := by rw [hIW₂_id, Matrix.one_mul, Matrix.mul_one]
      _ = Y l ⊗ₘ (Wᴴ * KR l * W) := by
            dsimp [IW₂]
            rw [matTensor_eq_rect (Y l) (KR l), matTensorRect_conjTranspose, conjTranspose_one,
              matTensorRect_mul, matTensorRect_mul, Matrix.one_mul, Matrix.mul_one]
            rfl
  -- Check `0 < (Tr (Wᴴ * KR 1 * W)).re` from non-orthogonality `0 < (Tr (K 0 * K 1)).re`!
  let L₀ := Wᴴ * KR 0 * W
  let M₁ := Wᴴ * KR 1 * W
  have hL₀_pd : IsPD L₀ := by
    dsimp [L₀]
    rw [hKR0_diag]
    exact isPD_coordEmbed_compress_pos_diag S (fun j hj => (Finset.mem_filter.mp hj).2)
  have hM₁_psd : IsPSD M₁ := by
    have h1 : Wᴴ * KR 1 * W = Wᴴ * KR 1 * (Wᴴ)ᴴ := by simp
    dsimp [M₁]; rw [h1]; exact (hKR_valid 1).1.conj Wᴴ
  let t₁ : ℝ := (Matrix.trace M₁).re
  have ht₁_pos : 0 < t₁ := by
    by_contra hnot
    have ht₁_zero : t₁ = 0 := le_antisymm (not_lt.mp hnot) hM₁_psd.trace_re_nonneg
    have hM₁_zero : M₁ = 0 :=
      eq_zero_of_isPD_trace_mul_psd_re_zero (isPD_one _) hM₁_psd
        (by rw [Matrix.one_mul]; exact ht₁_zero)
    have htr_prod : Matrix.trace (K 0 * K 1) = 0 := by
      calc
        Matrix.trace (K 0 * K 1)
            = Matrix.trace (U * ((Uᴴ * K 0 * U) * (Uᴴ * K 1))) := by
              have h1 : U * ((Uᴴ * K 0 * U) * (Uᴴ * K 1)) = (U * Uᴴ) * K 0 * (U * Uᴴ) * K 1 := by
                simp [Matrix.mul_assoc]
              rw [h1, hU_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.trace (((Uᴴ * K 0 * U) * (Uᴴ * K 1)) * U) := Matrix.trace_mul_comm U _
        _ = Matrix.trace (KR 0 * KR 1) := by dsimp [KR, rotateCatalyst]; simp [Matrix.mul_assoc]
        _ = Matrix.trace (W * (L₀ * Wᴴ * KR 1)) := by
              have h1 : W * (L₀ * Wᴴ * KR 1) = (W * L₀ * Wᴴ) * KR 1 := by simp [Matrix.mul_assoc]
              rw [h1]; dsimp [L₀]; rw [hKR0_supp.2.2]
        _ = Matrix.trace ((L₀ * Wᴴ * KR 1) * W) := Matrix.trace_mul_comm W _
        _ = Matrix.trace (L₀ * M₁) := by dsimp [M₁]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hM₁_zero, Matrix.mul_zero, trace_zero]
    have hpos := hK.2.2 0 1
    rw [htr_prod, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let L : Experiment 2 S.card := ![L₀, ((t₁⁻¹ : ℝ) : ℂ) • M₁]
  have hL_conv : BranchConvertible k (X ⊗ₑ L) (Y ⊗ₑ L) := by
    refine ⟨Φ', fun j =>
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hrank j)), fun l => ?_⟩
    fin_cases l
    · exact hΦ'_sub 0
    · change Φ'.apply (X 1 ⊗ₘ L 1) = Y 1 ⊗ₘ L 1
      have hL1_def : L 1 = ((t₁⁻¹ : ℝ) : ℂ) • M₁ := rfl
      have hsmul : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (B : Matrix (Fin S.card) (Fin S.card) ℂ),
          A ⊗ₘ (c • B) = c • (A ⊗ₘ B) := by
        intro m A c B; ext p q; simp [matTensor_apply, mul_left_comm]
      rw [hL1_def, hsmul, hsmul, Φ'.apply_smul, hΦ'_sub 1]
  have hL1_psd : IsPSD (L 1) := hM₁_psd.smul_real (inv_nonneg.mpr (le_of_lt ht₁_pos))
  have hL_valid : IsValidExperiment L := by
    intro l
    fin_cases l
    · refine ⟨hL₀_pd.isPSD, ?_⟩
      change Matrix.trace (Wᴴ * KR 0 * W) = 1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, coordEmbed_mul_conjTranspose,
        hKR0_supp.1, (hKR_valid 0).2]
    · refine ⟨hL1_psd, ?_⟩
      change Matrix.trace (((t₁⁻¹ : ℝ) : ℂ) • M₁) = 1
      rw [trace_smul, smul_eq_mul]
      have him : (Matrix.trace M₁).im = 0 := isHermitian_trace_im_zero hM₁_psd.1
      have htrM : Matrix.trace M₁ = (t₁ : ℂ) := by
        apply Complex.ext <;> simp [t₁, him]
      rw [htrM]
      norm_cast
      exact inv_mul_cancel₀ (ne_of_gt ht₁_pos)
  have hL_sum_pd : IsPD (L 0 + L 1) := by
    refine ⟨(hL₀_pd.isPSD.add hL1_psd).1, fun v hv => ?_⟩
    rw [vecQuad_add, Complex.add_re]
    exact add_pos_of_pos_of_nonneg (hL₀_pd.2 v hv) (hL1_psd.2 v)
  have hL_nonorth : IsPairwiseNonOrthogonal L := by
    refine ⟨hS_pos, hL_valid, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · by_contra hnot
      have hz : (Matrix.trace (L 0 * L 0)).re = 0 :=
        le_antisymm (not_lt.mp hnot) (trace_mul_psd_re_nonneg hL₀_pd.isPSD hL₀_pd.isPSD)
      have h0 := eq_zero_of_isPD_trace_mul_psd_re_zero hL₀_pd hL₀_pd.isPSD hz
      have htr1 : Matrix.trace L₀ = 1 := (hL_valid 0).2
      rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · by_contra hnot
      have hz : (Matrix.trace (L 0 * L 1)).re = 0 :=
        le_antisymm (not_lt.mp hnot) (trace_mul_psd_re_nonneg hL₀_pd.isPSD hL1_psd)
      have h0 := eq_zero_of_isPD_trace_mul_psd_re_zero hL₀_pd hL1_psd hz
      have htr1 := (hL_valid 1).2
      rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · rw [Matrix.trace_mul_comm]
      by_contra hnot
      have hz : (Matrix.trace (L 0 * L 1)).re = 0 :=
        le_antisymm (not_lt.mp hnot) (trace_mul_psd_re_nonneg hL₀_pd.isPSD hL1_psd)
      have h0 := eq_zero_of_isPD_trace_mul_psd_re_zero hL₀_pd hL1_psd hz
      have htr1 := (hL_valid 1).2
      rw [h0, trace_zero] at htr1; exact zero_ne_one htr1
    · have hsq : IsPSD (L 1 * L 1) := by
        have hL1_sq : L 1 * L 1 = L 1 * (L 1)ᴴ := by rw [hL1_psd.1.eq]
        rw [hL1_sq]
        exact isPSD_mul_conjTranspose (L 1)
      by_contra hnot
      have hz : (Matrix.trace (L 1 * L 1)).re = 0 :=
        le_antisymm (not_lt.mp hnot) hsq.trace_re_nonneg
      have hsq0 : L 1 * L 1 = 0 :=
        eq_zero_of_isPD_trace_mul_psd_re_zero (isPD_one _) hsq (by rw [Matrix.one_mul]; exact hz)
      have hL1_0 : L 1 = 0 := by
        ext a b
        by_contra hne
        have hcol : L 1 *ᵥ Pi.single b 1 ≠ 0 := by
          intro hcol0
          have h1 := congrFun hcol0 a
          have h2 : L 1 a b = 0 := by simpa [mulVec_single_one] using h1
          exact hne h2
        have hq := vecQuad_conj (L 1)ᴴ (1 : Matrix (Fin S.card) (Fin S.card) ℂ) (Pi.single b 1)
        rw [Matrix.mul_one, conjTranspose_conjTranspose, hL1_psd.1.eq, hsq0, vecQuad_zero] at hq
        have hpos := (isPD_one _).2 (L 1 *ᵥ Pi.single b 1) hcol
        rw [← hq] at hpos; simp at hpos
      have htr1 := (hL_valid 1).2
      rw [hL1_0, trace_zero] at htr1; exact zero_ne_one htr1
  refine ⟨S.card, L, hS_pos, hS_le, hL_nonorth, hL₀_pd, ?_, hL_sum_pd, hL_conv, ?_⟩
  · intro hK1_pd
    have hKR1_pd : IsPD (KR 1) := by
      refine ⟨(hKR_valid 1).1.1, fun v hv => ?_⟩
      have hKR1_eq : KR 1 = Uᴴ * K 1 * (Uᴴ)ᴴ := by dsimp [KR, rotateCatalyst]; simp
      rw [hKR1_eq, vecQuad_conj, conjTranspose_conjTranspose]
      apply hK1_pd.2 (U *ᵥ v)
      intro hz; apply hv
      calc
        v = (Uᴴ * U) *ᵥ v := by rw [hU_star, one_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ v) := (mulVec_mulVec v Uᴴ U).symm
        _ = 0 := by rw [hz, mulVec_zero]
    have hM1_pd : IsPD M₁ := isPD_coordEmbed_compress S hKR1_pd
    refine ⟨hL1_psd.1, fun v hv => ?_⟩
    change 0 < (vecQuad (((t₁⁻¹ : ℝ) : ℂ) • M₁) v).re
    rw [vecQuad_smul_real]
    exact mul_pos (inv_pos.mpr ht₁_pos) (hM1_pd.2 v hv)
  · intro hcomm
    have hKR_comm : KR 0 * KR 1 = KR 1 * KR 0 := by
      dsimp [KR, rotateCatalyst]
      calc
        (Uᴴ * K 0 * U) * (Uᴴ * K 1 * U)
            = Uᴴ * (K 0 * (U * Uᴴ) * K 1) * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * (K 0 * K 1) * U := by rw [hU_mul, Matrix.mul_one]
        _ = Uᴴ * (K 1 * K 0) * U := by rw [hcomm]
        _ = Uᴴ * (K 1 * (U * Uᴴ) * K 0) * U := by rw [hU_mul, Matrix.mul_one]
        _ = (Uᴴ * K 1 * U) * (Uᴴ * K 0 * U) := by simp [Matrix.mul_assoc]
    -- Since `KR 0 = diag(eig₀)` and `S = {j | 0 < eig₀ j}`, `KR 0 * KR 1 = KR 1 * KR 0` implies `P * KR 1 = KR 1 * P`!
    have hP_KR1 : P * KR 1 = KR 1 * P := by
      ext i j
      dsimp [P, coordProj]
      rw [diagonal_mul, mul_diagonal]
      have hij := congrFun (congrFun hKR_comm i) j
      rw [hKR0_diag, diagonal_mul, mul_diagonal] at hij
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hi, hj]
      · have hei : 0 < eig₀ i := (Finset.mem_filter.mp hi).2
        have hnotj : ¬(0 < eig₀ j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
        have hej : eig₀ j = 0 := le_antisymm (not_lt.mp hnotj) (heig_nn j)
        rw [hej, Complex.ofReal_zero, mul_zero] at hij
        have hne : (eig₀ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hei)
        have h0 : KR 1 i j = 0 := (mul_eq_zero.mp hij).resolve_left hne
        simp [hi, hj, h0]
      · have hnoti : ¬(0 < eig₀ i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        have hei : eig₀ i = 0 := le_antisymm (not_lt.mp hnoti) (heig_nn i)
        have hej : 0 < eig₀ j := (Finset.mem_filter.mp hj).2
        rw [hei, Complex.ofReal_zero, zero_mul] at hij
        have hne : (eig₀ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hej)
        have h0 : KR 1 i j = 0 := (mul_eq_zero.mp hij.symm).resolve_right hne
        simp [hi, hj, h0]
      · simp [hi, hj]
    change L₀ * (((t₁⁻¹ : ℝ) : ℂ) • M₁) = (((t₁⁻¹ : ℝ) : ℂ) • M₁) * L₀
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply congrArg (fun Z : Matrix (Fin S.card) (Fin S.card) ℂ => ((t₁⁻¹ : ℝ) : ℂ) • Z)
    dsimp [L₀, M₁]
    have hPKR0 : P * KR 0 = KR 0 := hKR0_supp.1
    have hKR0P : KR 0 * P = KR 0 := hKR0_supp.2.1
    have hWW_P : W * Wᴴ = P := coordEmbed_mul_conjTranspose S
    have hPW : Wᴴ * P = Wᴴ := by
      calc
        Wᴴ * P = Wᴴ * (W * Wᴴ) := by rw [hWW_P]
        _ = (Wᴴ * W) * Wᴴ := by simp [Matrix.mul_assoc]
        _ = Wᴴ := by rw [hWW, Matrix.one_mul]
    calc
      (Wᴴ * KR 0 * W) * (Wᴴ * KR 1 * W)
          = Wᴴ * ((KR 0 * P) * KR 1) * W := by rw [← hWW_P]; simp [Matrix.mul_assoc]
      _ = Wᴴ * (KR 0 * KR 1) * W := by rw [hKR0P]
      _ = Wᴴ * (KR 1 * KR 0) * W := by rw [hKR_comm]
      _ = Wᴴ * (KR 1 * (P * KR 0)) * W := by rw [hPKR0]
      _ = Wᴴ * ((KR 1 * P) * KR 0) * W := by simp [Matrix.mul_assoc]
      _ = Wᴴ * ((P * KR 1) * KR 0) * W := by rw [hP_KR1]
      _ = (Wᴴ * P) * KR 1 * (P * KR 0) * W := by rw [hPKR0]; simp [Matrix.mul_assoc]
      _ = Wᴴ * KR 1 * (W * Wᴴ) * KR 0 * W := by rw [hPW, hWW_P]; simp [Matrix.mul_assoc]
      _ = (Wᴴ * KR 1 * W) * (Wᴴ * KR 0 * W) := by simp [Matrix.mul_assoc]

theorem branch_compress_nonorthogonal_catalyst_to_faithful {k d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_c}
    (hX : IsFaithfulExperiment X) (hY : IsValidExperiment Y)
    (hK : IsPairwiseNonOrthogonal K)
    (hconv : BranchConvertible k (X ⊗ₑ K) (Y ⊗ₑ K)) :
    ∃ (d'_c : ℕ) (L : Experiment 2 d'_c),
      0 < d'_c ∧ d'_c ≤ d_c ∧
      IsFaithfulExperiment L ∧
      BranchConvertible k (X ⊗ₑ L) (Y ⊗ₑ L) ∧
      (K 0 * K 1 = K 1 * K 0 → L 0 * L 1 = L 1 * L 0) := by
  -- Step 1: Compress onto `supp(K 0 + K 1)`
  obtain ⟨d₁_c, K₁, _, hd₁_le, hK₁_no, hK₁_sum, hK₁_conv, hK₁_comm⟩ :=
    branch_compress_catalyst_to_joint_pd hX hK hconv
  -- Step 2: Compress onto `supp(K₁ 0)` so that row `0` becomes `IsPD`
  obtain ⟨d₂_c, K₂, _, hd₂_le, hK₂_no, hK₂_0_pd, _, hK₂_sum, hK₂_conv, hK₂_comm⟩ :=
    branch_compress_catalyst_row0_to_pd hX (fun l => (hY l).2) hK₁_no hK₁_sum hK₁_conv
  -- Step 3: Swap rows `0 ↔ 1`, compress onto `supp(K₂ 1)` while preserving `IsPD (K₂ 0)`, and swap back!
  have hX_sw : IsFaithfulExperiment (swapBinaryExp X) := fun i => by
    fin_cases i <;> [exact hX 1; exact hX 0]
  have hY_sw : ∀ l : Fin 2, Matrix.trace (swapBinaryExp Y l) = 1 := fun l => by
    fin_cases l <;> [exact (hY 1).2; exact (hY 0).2]
  have hK₂_sw_no : IsPairwiseNonOrthogonal (swapBinaryExp K₂) := by
    refine ⟨hK₂_no.1, fun i => by fin_cases i <;> [exact hK₂_no.2.1 1; exact hK₂_no.2.1 0],
      fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact hK₂_no.2.2 1 1
    · exact hK₂_no.2.2 1 0
    · exact hK₂_no.2.2 0 1
    · exact hK₂_no.2.2 0 0
  have hK₂_sw_sum : IsPD (swapBinaryExp K₂ 0 + swapBinaryExp K₂ 1) := by
    change IsPD (K₂ 1 + K₂ 0)
    rw [add_comm]; exact hK₂_sum
  have hK₂_sw_conv : BranchConvertible k (swapBinaryExp X ⊗ₑ swapBinaryExp K₂)
      (swapBinaryExp Y ⊗ₑ swapBinaryExp K₂) := by
    rcases hK₂_conv with ⟨Φ, hrank, hΦ⟩
    exact ⟨Φ, hrank, fun i => by fin_cases i <;> [exact hΦ 1; exact hΦ 0]⟩
  obtain ⟨d'_c, L_sw, hd'_pos, hd'_le, hLsw_no, hLsw_0_pd, hLsw_1_pd, _, hLsw_conv, hLsw_comm⟩ :=
    branch_compress_catalyst_row0_to_pd hX_sw hY_sw hK₂_sw_no hK₂_sw_sum hK₂_sw_conv
  let L := swapBinaryExp L_sw
  have hL_faith : IsFaithfulExperiment L := by
    intro i
    fin_cases i
    · exact ⟨hLsw_1_pd hK₂_0_pd, (hLsw_no.2.1 1).2⟩
    · exact ⟨hLsw_0_pd, (hLsw_no.2.1 0).2⟩
  have hL_conv : BranchConvertible k (X ⊗ₑ L) (Y ⊗ₑ L) := by
    rcases hLsw_conv with ⟨Ψ, hrank, hΨ⟩
    exact ⟨Ψ, hrank, fun i => by fin_cases i <;> [exact hΨ 1; exact hΨ 0]⟩
  refine ⟨d'_c, L, hd'_pos, le_trans hd'_le (le_trans hd₂_le hd₁_le), hL_faith, hL_conv, ?_⟩
  intro hcomm
  have hc₂ : K₂ 0 * K₂ 1 = K₂ 1 * K₂ 0 := hK₂_comm (hK₁_comm hcomm)
  have hc_sw : swapBinaryExp K₂ 0 * swapBinaryExp K₂ 1 =
      swapBinaryExp K₂ 1 * swapBinaryExp K₂ 0 := hc₂.symm
  exact (hLsw_comm hc_sw).symm

end QuantumCat
