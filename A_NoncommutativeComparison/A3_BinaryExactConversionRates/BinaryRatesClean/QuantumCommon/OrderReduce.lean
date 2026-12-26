import QuantumCommon.OrderCompress
import QuantumCommon.OrderCancel

/-! From nonorthogonal auxiliary inputs to a single nonzero shared
support. No factor is discarded from the output of the positive map. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {E F U : Sq J} {c δ : ℝ}

theorem domain_nonzero (hk : K.PosSemidef) (hl : L.PosSemidef)
    (h : supportedIn K L) (hn : K ≠ 0) : L ≠ 0 := by
  intro e
  have eq := domain_fix (E:=0) hk hl h (by rw [e,Matrix.zero_mul])
  exact hn (by rwa [Matrix.zero_mul,eq_comm] at eq)

omit [DecidableEq J] in
theorem domain_trace_pos (hs : S.PosSemidef) (hn : S ≠ 0) : 0 < S.trace.re := by
  obtain ⟨hg,hi⟩ := Complex.nonneg_iff.mp hs.trace_nonneg
  exact hg.lt_of_ne fun e => hn (hs.trace_eq_zero_iff.mp (Complex.ext e.symm hi.symm))

theorem domain_left (T : PositiveTP J (I × J))
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (hle : supportedIn L K) (hn : L ≠ 0) :
    ∃ R : Sq J, R.PosSemidef ∧ R ≠ 0 ∧ supportedIn R L ∧ supportedIn L R ∧
      (A ⊗ₖ R - (x:ℂ) • T.act R).PosSemidef := by
  obtain ⟨R,hr,hrk,_,hrl,er,_⟩ := profile_zero_short hk hl
  have hlr := short_aux_full hk hl hle hr hrk hrl er
  have hrl' := domain_trans (domain_map T hrl) (domain_of_scaled hy hB)
  have hw : supportedIn (T.act R) ((1:Sq I) ⊗ₖ L) :=
    domain_trans hrl' (domain_tensor hb hl (domain_one hb)
      (domain_of_le (by rw [sub_self]; exact PosSemidef.zero)))
  refine ⟨R,hr,domain_nonzero hl hr hlr hn,hrl,hlr,?_⟩
  exact short_aux_bound ha hk hl hr hrk hrl er
    ((T.positive _ hr).smul (show (0:ℂ) ≤ (x:ℂ) by exact_mod_cast hx.le))
    (order_map_mono T hx hA hrk) (domain_scale hx hw)

theorem uniform_right (hk : K.PosSemidef) (hl : L.PosSemidef) (hne : K*L ≠ 0) :
    ∃ V : Sq J, V.PosSemidef ∧ V ≠ 0 ∧ supportedIn V K ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {x y : ℝ}
        (T : PositiveTP J (I × J)), A.PosSemidef → B.PosSemidef → 0 < x → 0 < y →
        (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef → (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef →
        (B ⊗ₖ V - (y:ℂ) • T.act V).PosSemidef := by
  obtain ⟨E,F,U,c,δ,t,s,u,he,hee,hf,hff,hu,_,hun,hc,hd,hek,hfl,hke,_,hlu,
    hfu,hwu,hD,hgap⟩ := source_sector hk hl hne
  obtain ⟨S,hs,hls,_,hsu,es,_⟩ := profile_zero_short hl hu
  have hus := short_aux_full hl hu ⟨u,hlu⟩ hs hls hsu es
  have hs' := hs.mul_mul_conjTranspose_same E
  rw [he.1.eq] at hs'
  have ht := domain_trace hee hf hs (domain_fix hs hu hsu hfu) hwu hu hsu
  have ht' := mul_pos hc (domain_trace_pos hs (domain_nonzero hu hs hus hun))
  have hn : E*S*E ≠ 0 := by
    rw [← ht] at ht'
    intro h
    simp [h] at ht'
  refine ⟨E*S*E,hs',hn,domain_trans (domain_of_cut hs he hee) ⟨t,hke⟩,?_⟩
  intro I f d A B x y T ha hb hx hy hA hB
  obtain ⟨eq,hpt⟩ := domain_peak T ha hb hx hy hA hB hk hl he hee hek ⟨t,hke⟩
    hf hff hfl hu hfu hwu hD hd hgap hs hls hsu
  have hb' := short_aux_bound hb hl hu hs hls hsu es
    ((T.positive _ hs).smul (show (0:ℂ) ≤ (y:ℂ) by exact_mod_cast hy.le))
    (order_map_mono T hy hB hls) (domain_scale hy hpt)
  have h := hb'.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ E)
  rw [conjTranspose_kronecker,conjTranspose_one,he.1.eq,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,eq] at h
  exact h

theorem domain_right (T : PositiveTP J (I × J))
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) (hne : K*L ≠ 0) :
    ∃ V : Sq J, V.PosSemidef ∧ V ≠ 0 ∧ supportedIn V K ∧
      (B ⊗ₖ V - (y:ℂ) • T.act V).PosSemidef := by
  obtain ⟨V,hv,hn,hvk,g⟩ := uniform_right hk hl hne
  exact ⟨V,hv,hn,hvk,g T ha hb hx hy hA hB⟩

theorem domain_reduce (T : PositiveTP J (I × J))
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) (hne : K*L ≠ 0) :
    ∃ R V : Sq J, R.PosSemidef ∧ V.PosSemidef ∧ R ≠ 0 ∧ V ≠ 0 ∧
      supportedIn R V ∧ supportedIn V R ∧
      (A ⊗ₖ R - (x:ℂ) • T.act R).PosSemidef ∧ (B ⊗ₖ V - (y:ℂ) • T.act V).PosSemidef := by
  obtain ⟨V,hv,hn,hvk,hb'⟩ := domain_right T ha hb hx hy hA hB hk hl hne
  obtain ⟨R,hr,hn',hrv,hvr,ha'⟩ := domain_left T ha hb hx hy hA hb' hk hv hvk hn
  exact ⟨R,V,hr,hv,hn',hn,hrv,hvr,ha',hb'⟩

end QuantumCommon
