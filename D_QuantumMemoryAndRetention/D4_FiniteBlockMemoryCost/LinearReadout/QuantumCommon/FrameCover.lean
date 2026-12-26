import QuantumCommon.PureCorner
import QuantumCommon.TapCorner
import QuantumCommon.OrbitFreqPure

noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder
variable {σ ι : Type} [Fintype ι] {k : ℕ} {X : σ → Matrix ι ι ℂ}

def smallOrbit (k : ℕ) (X : σ → Matrix ι ι ℂ) (x : ι → ℂ) :=
  ∃ W : Submodule ℂ (ι → ℂ), x ∈ W ∧ (∀ i y, y ∈ W → X i *ᵥ y ∈ W) ∧
    Module.finrank ℂ W ≤ k

def orbitCover (k : ℕ) (X : σ → Matrix ι ι ℂ) :=
  Submodule.span ℂ {x | smallOrbit k X x}

theorem smallOrbit_of_span {β : Type} [Fintype β] {x : ι → ℂ}
    (v : β → ι → ℂ) (hk : Fintype.card β ≤ k) (hx : x ∈ Submodule.span ℂ (Set.range v))
    (hi : ∀ i b, X i *ᵥ v b ∈ Submodule.span ℂ (Set.range v)) : smallOrbit k X x := by
  refine ⟨_,hx,?_,(finrank_range_le_card v).trans hk⟩
  intro i y hy
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨b,rfl⟩ := hz; exact hi i b
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mulVec_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hy

theorem cover_fin {d : ℕ} [NeZero d] {Y : σ → Matrix (Fin d) (Fin d) ℂ}
    (hk : 1 ≤ k) (hy : ∀ i, (Y i).PosSemidef)
    (h : ∀ i y, Y i *ᵥ y ∈ orbitCover k Y) : ViaMemory k Y Y := by
  classical
  apply (block_memory_iff (NeZero.pos d) hy).mpr
  intro E he
  by_cases hz : ∀ x, smallOrbit k Y x → E *ᵥ x = 0
  · have hh : orbitCover k Y ≤ LinearMap.ker E.mulVecLin :=
      Submodule.span_le.mpr (fun x hx => hz x hx)
    refine (dormant_block he ?_).trans hk
    intro i
    rw [← he.1.1 i]
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,zero_mulVec]
    exact hh (h i _)
  push Not at hz
  obtain ⟨x,⟨W,hx,hi,hr⟩,hn⟩ := hz
  have ht (l : List σ) : tapWord Y l (E *ᵥ x) ∈ W.map E.mulVecLin := by
    induction l with
    | nil => exact ⟨x,hx,rfl⟩
    | cons i l ih =>
      obtain ⟨y,hy,hy'⟩ := ih
      refine ⟨_,hi i y hy,?_⟩
      rw [tapWord,← hy',mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,he.1.1 i,mulVec_mulVec]
  have hle : LinearMap.range E.mulVecLin ≤ W.map E.mulVecLin := by
    rw [tap_range_eq (fun i => (hy i).isHermitian) he hn (by rw [mulVec_mulVec,he.1.2.2])]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact ht l
  exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le _ _).trans hr)

theorem cover_upper [Nonempty ι] [DecidableEq ι] (hk : 1 ≤ k) (hx : ∀ i, (X i).PosSemidef)
    (h : ∀ i y, X i *ᵥ y ∈ orbitCover k X) : ViaMemory k X X := by
  let e := Fintype.equivFin ι
  let Y := fun i => reindex e e (X i)
  let T : (ι → ℂ) →ₗ[ℂ] (Fin (Fintype.card ι) → ℂ) :=
    { toFun := fun f => f ∘ e.symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (i) (x) : T (X i *ᵥ x) = Y i *ᵥ T x := by
    funext b
    exact (e.symm.sum_comp (fun j => X i (e.symm b) j * x j)).symm
  have he' : orbitCover k X ≤ (orbitCover k Y).comap T := by
    apply Submodule.span_le.mpr
    rintro x ⟨W,hx',hi,hr⟩
    change T x ∈ orbitCover k Y
    apply Submodule.subset_span
    refine ⟨W.map T,⟨x,hx',rfl⟩,?_,(Submodule.finrank_map_le _ _).trans hr⟩
    rintro i y ⟨z,hz,rfl⟩
    exact ⟨_,hi i z hz,he i z⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_pos.ne'⟩
  rw [memory_rank_iff,rankExact_reindex e,← memory_rank_iff]
  apply cover_fin (Y := Y) hk (fun i => (hx i).submatrix e.symm)
  intro i y
  have hy : T (X i *ᵥ (y ∘ e)) ∈ orbitCover k Y := he' (h i _)
  have hf : T (y ∘ e) = y := by funext j; exact congrArg y (e.apply_symm_apply j)
  rwa [he,hf] at hy

end QuantumCommon
