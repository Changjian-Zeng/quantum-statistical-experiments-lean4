import QuantumCommon.ArcSparse

/-! A basis and all its left multiplication coefficients can be fixed
from the first alphabet before the second system is specified. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 800000
variable {I J τ σ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : σ → Sq I} {B : σ → Sq J} {m : ℕ} {L : Fin m → List σ}
  {r : Fin m → ℂ} {s : σ → Fin m → Fin m → ℂ}
  {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

def ArcTaylorCutRelations (A : σ → Sq I) {m : ℕ} (L : Fin m → List σ)
    (r : Fin m → ℂ) (s : σ → Fin m → Fin m → ℂ) : Prop :=
  1 = ∑ j, r j • indexWord A (L j) ∧
  ∀ e i, indexWord A (e :: L i) = ∑ j, s e i j • indexWord A (L j)

theorem arcTaylorCut_select (A : σ → Sq I) :
    ∃ m ≤ Fintype.card I ^ 2, ∃ L : Fin m → List σ,
      (∀ i, (L i).length ≤ Fintype.card I ^ 2) ∧
      LinearIndependent ℂ (fun i => indexWord A (L i)) ∧
      ∃ r s, ArcTaylorCutRelations A L r s := by
  let d := finrank ℂ (Sq I)
  have hd : d = Fintype.card I ^ 2 := by simp [d,Module.finrank_matrix,sq]
  let T : σ → Sq I →ₗ[ℂ] Sq I := fun e =>
    { toFun := fun M => A e * M
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let S := {v | ∃ l : List σ, l.length ≤ d ∧ indexWord A l = v}
  let W := Submodule.span ℂ S
  have hw (l : List σ) : indexWord A l ∈ W :=
    arcTaylorCut_linear (indexWord A) T (fun _ _ => rfl) W
      (fun k hk => Submodule.subset_span ⟨k,hk,rfl⟩) l
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  change ∀ i, ∃ l : List σ, l.length ≤ d ∧ indexWord A l = f i at hf
  choose L hL he using hf
  have e : (fun i => indexWord A (L i)) = f := funext he
  rw [← e] at hs hi
  refine ⟨finrank ℂ W,(Submodule.finrank_le _).trans hd.le,L,
    fun i => (hL i).trans hd.le,hi,?_⟩
  have hc (l : List σ) : ∃ c : Fin (finrank ℂ W) → ℂ,
      ∑ j, c j • indexWord A (L j) = indexWord A l := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ
      (v := fun j => indexWord A (L j))).mp
    rw [hs]
    exact hw l
  choose c hc using hc
  exact ⟨c [],fun e i => c (e :: L i),(hc []).symm,fun e i => (hc (e :: L i)).symm⟩

theorem arcTaylorCut_selected (ha : ArcTaylorCutRelations A L r s)
    (hb : ArcTaylorCutRelations B L r s) (U : Sq I) (V : Sq J)
    (he : ∀ i, (indexWord A (L i) * U).trace = (indexWord B (L i) * V).trace)
    (l : List σ) : (indexWord A l * U).trace = (indexWord B l * V).trace := by
  apply arcTaylorCut_verify (L := L) _ U V he l
  constructor
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨r,?_⟩
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.smul_fst,arcTaylorCut_pair] using ha.1.symm
    · simpa only [Prod.snd_sum,Prod.smul_snd,arcTaylorCut_pair] using hb.1.symm
  · intro e i
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨s e i,?_⟩
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.smul_fst,arcTaylorCut_pair] using (ha.2 e i).symm
    · simpa only [Prod.snd_sum,Prod.smul_snd,arcTaylorCut_pair] using (hb.2 e i).symm

theorem arcTaylorCut_transfer (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) (e : σ → τ × ℤ)
    (ha : ArcTaylorCutRelations (arcRootLetter X u ∘ e) L r s) :
    ArcTaylorCutRelations (arcRootLetter Y u ∘ e) L r s := by
  let A := arcRootLetter X u ∘ e
  let B := arcRootLetter Y u ∘ e
  have hw (l : List σ) : ArcRootLink X Y u (indexWord A l) (indexWord B l) := by
    simpa only [indexWord,A,B,List.map_map] using
      ArcRootLink.word (X := X) (Y := Y) (u := u) (l.map e)
  have hc (l : List σ) (c : Fin m → ℂ)
      (h : indexWord A l = ∑ j, c j • indexWord A (L j)) :
      indexWord B l = ∑ j, c j • indexWord B (L j) := by
    have hg : (∑ j, c j • arcTaylorCut_pair A B (L j)) ∈ arcRootGraph X Y u :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hw (L j))
    have ht := arcRoot_graph_mem (⟨_,hg⟩ : arcRootGraph X Y u)
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,arcTaylorCut_pair] at ht
    have hd := (hw l).sub ht
    have hz := (hd.star hx hy).gram hx hy he hd
    rw [h,sub_self,conjTranspose_zero,Matrix.zero_mul,trace_zero] at hz
    exact sub_eq_zero.mp (arcRoot_gram_zero (mpow_posDef (hy u).1 _) hz.symm)
  exact ⟨hc [] r ha.1,fun a i => hc (a :: L i) (s a i) (ha.2 a i)⟩

/-- For each fixed target dimension the same source certificate tests all
targets. The alphabet is finite whenever the set of row labels is finite. -/
theorem arcTaylorCut_universal (X : τ → Sq I) (u : τ) (J : Type)
    [Fintype J] [DecidableEq J] (hx : ∀ i, State (X i)) :
    ∃ m ≤ Fintype.card I ^ 2, ∃ L : Fin m → List (ArcSymbol τ I J),
      (∀ i, (L i).length ≤ Fintype.card I ^ 2) ∧
      LinearIndependent ℂ (fun i => indexWord (arcCode X u J) (L i)) ∧
      ∃ r s, ArcTaylorCutRelations (arcCode X u J) L r s ∧
      ∀ Y : τ → Sq J, (∀ i, State (Y i)) →
        (Exact X Y ∧ Exact Y X ↔ ArcTaylorCutRelations (arcRightCode Y u I) L r s ∧
          ∀ i, arcRootShifted X u ((L i).map arcDecode) =
            arcRootShifted Y u ((L i).map arcDecode)) := by
  obtain ⟨m,hm,L,hl,hi,r,s,ha⟩ := arcTaylorCut_select (arcCode X u J)
  refine ⟨m,hm,L,hl,hi,r,s,ha,?_⟩
  intro Y hy
  constructor
  · intro h
    have he := arcRootShifted_necessary u hx hy h.1 h.2
    exact ⟨arcTaylorCut_transfer hx hy he arcDecode ha,fun i => he _⟩
  · rintro ⟨hb,he⟩
    apply (arcFinite_iff u hx hy).mp
    intro l _ h
    obtain ⟨w,rfl⟩ := arcDecode_surj (I := I) (J := J) l h
    simp only [arcRootShifted,indexWord,List.map_map] at he ⊢
    exact arcTaylorCut_selected ha hb (X u) (Y u) he w

end QuantumCommon
