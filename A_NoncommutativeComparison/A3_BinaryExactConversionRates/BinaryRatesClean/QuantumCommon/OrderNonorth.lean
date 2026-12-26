import QuantumCommon.OrderReduce
import QuantumCommon.OrderSourceGeneral
import QuantumCommon.OrderEndpoint
import QuantumCommon.Policies

/-! The auxiliary states need not have intersecting ranges.
The product must be nonzero, and both product outputs are exact. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

def overlapBlocks {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
    (X : Fin 2 → Sq ι) (Y : Fin 2 → Sq ο) (n m : ℕ) : Prop :=
  ∃ (κ : Type) (_f : Fintype κ) (_d : DecidableEq κ) (K L : Sq κ),
    IsQuantumState K ∧ IsQuantumState L ∧ K * L ≠ 0 ∧
    fixedBlocks X Y (binaryRows K L) n m

theorem overlap_contains_shared {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (h : sharedBlocks X Y n m) : overlapBlocks X Y n m := by
  obtain ⟨κ,f,d,R,V,hr,hv,⟨w,hw,⟨u,hu⟩,⟨v,hv'⟩⟩,h⟩ := h
  refine ⟨κ,f,d,R,V,hr,hv,?_,h⟩
  intro he
  change R *ᵥ u = w at hu
  change V *ᵥ v = w at hv'
  have h' : R *ᵥ w = 0 := by rw [← hv',mulVec_mulVec,he,zero_mulVec]
  have hz : star w ⬝ᵥ w = 0 := by
    calc
      _ = star (R *ᵥ u) ⬝ᵥ w := by rw [hu]
      _ = star u ⬝ᵥ (R *ᵥ w) := by
        rw [star_mulVec,dotProduct_mulVec,hr.1.1.eq]
      _ = 0 := by rw [h',dotProduct_zero]
  exact hw (dotProduct_star_self_eq_zero.mp hz)

theorem overlap_of_pairwise {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {d : ℕ}
    {R : Fin 2 → Sq (Fin d)} (ha : PairwiseAux R) (h : fixedBlocks X Y R n m) :
    overlapBlocks X Y n m := by
  have e : binaryRows (R 0) (R 1) = R := by
    funext i
    fin_cases i <;> rfl
  refine ⟨Fin d,inferInstance,inferInstance,R 0,R 1,ha.2.1 _,ha.2.1 _,?_,by rwa [e]⟩
  intro he
  have hp := ha.2.2 0 1
  simp [he] at hp

theorem nonorth_order_cancel (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) (hne : K*L ≠ 0)
    (hx : 0 < x) (hy : 0 < y)
    (he : x = commonProfile A B 0 ∨ y = commonProfile A B 1)
    (T : PositiveTP J (I × J))
    (hA : (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef)
    (hB : (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef) :
    ∃ W : Sq I, IsQuantumState W ∧ (A-(x:ℂ) • W).PosSemidef ∧
      (B-(y:ℂ) • W).PosSemidef := by
  obtain ⟨R,V,hr,hv,hn,_,hrv,_,hr',hv'⟩ := domain_reduce T ha hb hx hy hA hB hk hl hne
  apply order_cancel_at_either ha hb hr hv _ hx hy he T hr' hv'
  have h : ∃ w, w ≠ 0 ∧ w ∈ LinearMap.range R.mulVecLin := by
    by_contra! hz
    apply hn
    ext i j
    have e : R *ᵥ Pi.single j 1 = 0 :=
      by_contra fun h => hz _ h ⟨_,rfl⟩
    rw [mulVec_single_one] at e
    exact congrFun e i
  obtain ⟨w,hw,hw'⟩ := h
  exact ⟨w,hw,hw',domain_range hr hv hrv hw'⟩

theorem nonorth_endpoint_cancel (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : x^n = commonProfile A B 0 ^ m ∨ y^n = commonProfile A B 1 ^ m) :
    overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  refine ⟨?_,fun h => overlap_contains_shared (ordinary_shared h)⟩
  rintro ⟨κ,f,d,K,L,hk,hl,hi,h⟩
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  obtain ⟨T,hA,hB⟩ := source_common_map hx' hy' hk hl h
  have h' : x^n = commonProfile (tpow A m) (tpow B m) 0 ∨
      y^n = commonProfile (tpow A m) (tpow B m) 1 := by
    rwa [profile_tpow ha.1 hb.1 m (Set.left_mem_Icc.mpr zero_le_one),
      profile_tpow ha.1 hb.1 m (Set.right_mem_Icc.mpr zero_le_one)]
  exact (ordinary_iff_order hx' hy' ha hb n m).mpr
    (nonorth_order_cancel (tpow_psd ha.1 m) (tpow_psd hb.1 m)
      hk.1 hl.1 hi (pow_pos hx.1 n) (pow_pos hy.1 n) h' T hA hB)

end QuantumCommon
