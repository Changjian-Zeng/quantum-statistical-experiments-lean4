import QuantumCommon.OrderReduce
import QuantumCommon.OrderScaleLoss

/-! Only the first auxiliary row needs a spectral lower bound on its
support. The second output weight is retained without loss. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J] {K L V E U : Sq J} {d : ℝ}

theorem uniform_domination (hk : K.PosSemidef) (he : E.PosSemidef)
    (hee : E*E = E) (hek : E*K = K)
    (hd : 0 < d) (hkd : (K - (d:ℂ) • E).PosSemidef)
    (hu : IsQuantumState U) (huk : supportedIn U K) :
    (K - (d:ℂ) • U).PosSemidef := by
  have heu := domain_fix hu.1 hk huk hek
  have hue : U*E = U := by
    simpa only [conjTranspose_mul,he.1.eq,hu.1.1.eq] using congrArg Matrix.conjTranspose heu
  have h : ((1:Sq J)-U).PosSemidef := psd_le_one_of_trace_re_le_one hu.1 (by rw [hu.2]; simp)
  have h' := h.mul_mul_conjTranspose_same E
  rw [he.1.eq,Matrix.mul_sub, Matrix.mul_one,heu,Matrix.sub_mul,hee,hue] at h'
  have h'' := h'.smul (show (0:ℂ) ≤ (d:ℂ) by exact_mod_cast hd.le)
  rw [smul_sub] at h''
  simpa only [sub_add_sub_cancel] using hkd.add h''

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {x y : ℝ}

private theorem loss_one_row (hk : IsQuantumState K) (hv : V.PosSemidef) (hvn : V ≠ 0)
    (hvk : supportedIn V K) (he : E.PosSemidef) (hee : E*E = E) (hek : E*K = K)
    (hd : 0 < d) (hkd : (K - (d:ℂ) • E).PosSemidef)
    (hx : 0 < x) (T : PositiveTP J (I × J))
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ V - (y:ℂ) • T.act V).PosSemidef) :
    ∃ W : Sq I, IsQuantumState W ∧ (A - ((d*x:ℝ):ℂ) • W).PosSemidef ∧
      (B - (y:ℂ) • W).PosSemidef := by
  have htr := mask_trace_pos hv hvn
  obtain ⟨U,hu,eu⟩ := order_normalize hv htr rfl
  have huv : supportedIn U V := domain_of_scaled htr (by rw [eu,sub_self]; exact PosSemidef.zero)
  have hku := uniform_domination hk.1 he hee hek hd hkd hu (domain_trans huv hvk)
  obtain ⟨Φ,hΦ⟩ := exact_positive (exact_drop (binaryRows A B) (binaryRows K U) (by
    intro i
    fin_cases i
    · exact hk.2
    · exact hu.2))
  have eA : Φ.act (A ⊗ₖ K) = A := hΦ 0
  have eB : Φ.act (B ⊗ₖ U) = B := hΦ 1
  let W := Φ.act (T.act U)
  have hw : W.PosSemidef := Φ.positive _ (T.positive _ hu.1)
  refine ⟨W,⟨hw,by unfold W; rw [Φ.trace_eq,T.trace_eq,hu.2]⟩,?_,?_⟩
  · have h := Φ.positive _ (order_map_mono T hx hA hku)
    rw [map_sub,eA,map_smul,map_smul,map_smul,smul_smul,← Complex.ofReal_mul,mul_comm x d] at h
    exact h
  · have hV : (V.trace.re:ℂ) • (B ⊗ₖ U) = B ⊗ₖ V := by
      conv => rhs; rw [← eu]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    have h₀ : (B ⊗ₖ U - (y:ℂ) • T.act U).PosSemidef := by
      have hp := mask_trace_pos hv hvn
      have h := hB.smul (show (0:ℂ) ≤ ((V.trace.re:ℂ)⁻¹) by exact_mod_cast (inv_pos.mpr hp).le)
      have e : (V.trace.re:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [smul_sub,← hV,inv_smul_smul₀ e] at h
      have et : T.act V = (V.trace.re:ℂ) • T.act U := by rw [← map_smul,eu]
      rwa [et,smul_comm _ (y:ℂ),inv_smul_smul₀ e] at h
    have h₁ := Φ.positive _ h₀
    rw [map_sub,eB,map_smul] at h₁
    exact h₁

theorem uniform_weights (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hne : K*L ≠ 0) (he : E.PosSemidef) (hee : E*E = E) (hek : E*K = K)
    (hd : 0 < d) (hkd : (K - (d:ℂ) • E).PosSemidef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    (T : PositiveTP J (I × J))
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef) :
    ∃ W : Sq I, IsQuantumState W ∧ (A - ((d*x:ℝ):ℂ) • W).PosSemidef ∧
      (B - (y:ℂ) • W).PosSemidef := by
  obtain ⟨V,hv,hvn,hvk,hpush⟩ := uniform_right hk.1 hl.1 hne
  exact loss_one_row hk hv hvn hvk he hee hek hd hkd hx T hA (hpush T ha hb hx hy hA hB)

end QuantumCommon
