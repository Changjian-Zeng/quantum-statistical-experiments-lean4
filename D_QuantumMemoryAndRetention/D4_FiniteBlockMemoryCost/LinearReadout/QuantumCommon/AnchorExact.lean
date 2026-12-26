import QuantumCommon.AnchorWords
import QuantumCommon.TapSlice
import QuantumCommon.TapFixed
import QuantumCommon.TapCorner

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {r : ℕ} {L : Fin r → Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
  {J : Matrix (Fin d) (Fin d) ℂ} {T : Matrix (Fin a) (Fin a) ℂ}

variable {R : σ → Matrix (Fin a) (Fin a) ℂ}

theorem anchor_lower [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (hr : ∀ i, (R i).IsHermitian ∧ R i * D i = D i ∧ ∃ B, D i * B = R i)
    (he : IsMinProjIn (rowComm X) E)
    (hsum : ∑ j, L j = E ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))
    (hl : ∀ j, (L j).IsHermitian) (hrank : ∀ j, (L j).rank ≤ k)
    (hcomm : ∀ j i, L j * (X i ⊗ₖ D i) = (X i ⊗ₖ D i) * L j)
    (hj : arcAdmissible L E J T) (hD : scalarWords R T) : E.rank ≤ k := by
  obtain ⟨P,Q,hp,_,htq,hm,hqmin⟩ := pair_refine hj
  have hd0 := scalarWords.restrict hD hj.2.2.2.1 hp.2.2.2.1 htq
  have hall := anchor_words hx hd hr hp hm hqmin hd0 hl hcomm
  obtain ⟨hP,hp',hep,hQ,hq,hcommP⟩ := hp
  have hh (i) := (hx i).isHermitian
  obtain ⟨u,hu,hpu,hcol⟩ := tap_corner hh he hP hp' hep hall
  obtain ⟨j,v,w,hw,hqw,hj⟩ := tap_hit_fixed hep hq hQ.2 hu hpu hcol hsum hcommP
  have heu : E *ᵥ u = u := by
    calc
      _ = E *ᵥ (P *ᵥ u) := by rw [hpu]
      _ = u := by rw [mulVec_mulVec,hep,hpu]
  apply le_trans (tap_slice (K := L j) (w := w) hh he hu heu
    ⟨fun z => u z.1 * v z.2,hj⟩ ?_) (hrank j)
  intro l
  refine ⟨supportWord X hx l,supportWord D hd l,supportWord_entire hx l,
    supportWord_entire hd l,supportWord_one hx l,supportWord_joint hx hd (hcomm j) l,?_⟩
  rw [supportWord_zero hd R hr l]
  obtain ⟨b,hb,hb'⟩ := hd0 l
  exact tap_pair_nonzero hQ.1 hw hqw hb hb'


/-- Faithfulness is required only of the auxiliary rows. In particular
the system supports may have nontrivial holonomy or be orthogonal. -/
theorem faithful_auxiliary_cancel [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosDef)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) : ViaMemory k X X := by
  apply (block_memory_iff (NeZero.pos d) hx).mpr
  intro E he
  have hD i := (hd i).posSemidef
  obtain ⟨r,L,hsum,hl,hrank,hcomm,ht⟩ := support_cut hx hD he h
  have hj : arcAdmissible L E E 1 :=
    ⟨he.1.2,he.2.1,he.1.2.2,⟨by simp,one_mul _⟩,one_ne_zero,ht⟩
  refine anchor_lower (R := fun _ => 1) hx hD ?_ he hsum hl hrank hcomm hj ?_
  · intro i
    exact ⟨by simp,one_mul _,(D i)⁻¹,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hd i).isUnit)⟩
  · intro l
    refine ⟨1,one_ne_zero,?_⟩
    simp

end QuantumCommon
