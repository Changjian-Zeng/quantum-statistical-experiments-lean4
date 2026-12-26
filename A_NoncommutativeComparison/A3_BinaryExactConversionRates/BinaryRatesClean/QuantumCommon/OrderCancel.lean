import QuantumCommon.OrderGlue
import QuantumCommon.OrderScale

/-! Removing an exactly returned auxiliary pair at endpoint saturation. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

theorem order_cancel_at_zero (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (hi : ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin)
    (hx : 0 < x) (hy : 0 < y) (he : x = commonProfile A B 0)
    (T : PositiveTP J (I × J))
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef) :
    ∃ W : Sq I, IsQuantumState W ∧ (A-(x:ℂ) • W).PosSemidef ∧
      (B-(y:ℂ) • W).PosSemidef := by
  obtain ⟨P,hp,hpA,_,hpB,ep,_⟩ := profile_zero_short ha hb
  obtain ⟨S,hs,hsK,_,hsL,es,_⟩ := profile_zero_short hk hl
  have hh : 0 < S.trace.re := by
    rw [es]
    exact ((psd_root_positive hk hl).mpr hi).trans_le
      ((profile_min hk hl).2 ⟨0,Set.left_mem_Icc.mpr zero_le_one,rfl⟩)
  have hn : S ≠ 0 := by
    rintro rfl
    simp at hh
  obtain ⟨a,ha',hla,hc⟩ := scale_cancel I hl hs hn hsL
  have hab := order_map_mono T hy hB hla
  rw [map_smul,smul_smul,← Complex.ofReal_mul] at hab
  have hh' := short_output ha hb hk hl hp hpA hpB ep hs hsK hsL es hx
    (mul_pos hy ha') he (T.positive _ hs) (T.trace_eq S) (order_map_mono T hx hA hsK) hab
  obtain ⟨W,hw,ew⟩ := order_normalize hp hx (ep.trans he.symm)
  refine ⟨W,hw,by rwa [ew],hc _ _ ?_⟩
  have hws : T.act S = W ⊗ₖ S := by
    apply smul_right_injective _ (show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne')
    change (x:ℂ) • T.act S = (x:ℂ) • (W ⊗ₖ S)
    rw [hh',← ew]
    ext ⟨i,j⟩ ⟨u,v⟩
    change ((x:ℂ) * W i u) * S j v = (x:ℂ) * (W i u * S j v)
    exact mul_assoc _ _ _
  have e : ((y*a:ℝ):ℂ) • T.act S = ((y:ℂ) • W) ⊗ₖ ((a:ℂ) • S) := by
    rw [hws]
    ext ⟨i,j⟩ ⟨u,v⟩
    simp only [Complex.ofReal_mul,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
    ring
  rwa [← e]

theorem order_cancel_at_either (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (hi : ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin)
    (hx : 0 < x) (hy : 0 < y)
    (he : x = commonProfile A B 0 ∨ y = commonProfile A B 1)
    (T : PositiveTP J (I × J))
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef) :
    ∃ W : Sq I, IsQuantumState W ∧ (A-(x:ℂ) • W).PosSemidef ∧
      (B-(y:ℂ) • W).PosSemidef := by
  rcases he with he|he
  · exact order_cancel_at_zero ha hb hk hl hi hx hy he T hA hB
  rw [profile_one_swap ha hb] at he
  obtain ⟨v,hv,hk',hl'⟩ := hi
  obtain ⟨W,hw,hb',ha'⟩ := order_cancel_at_zero hb ha hl hk
    ⟨v,hv,hl',hk'⟩ hy hx he T hB hA
  exact ⟨W,hw,ha',hb'⟩

end QuantumCommon
