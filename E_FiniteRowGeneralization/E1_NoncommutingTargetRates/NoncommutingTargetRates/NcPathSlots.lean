import NcPathCap

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}

theorem PathFrame.q_card (f : PathFrame D U Q) : Fintype.card Q ≤ Fintype.card D := by
  rw [← f.card]
  simp

theorem PathCap.encoder (p : PathCap D m l g M E) (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (hw : KrausDegree g W.toCPMap) :
    Fintype.card (Register m l Q) * Nu M (PathEncoder W) ≤ E := by
  let _ : Nonempty U := ⟨f.u⟩
  apply p.register Q f.q_card
  have he := dim_channel_nu p.one W hw
  rw [f.card,Fintype.card_unit,Nat.cast_one,one_pow,one_mul] at he
  exact he

theorem PathCap.encoder_le (p : PathCap D m l g M E) (f : PathFrame D U Q)
    (W : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)))
    (hw : KrausDegree g W.toCPMap) :
    Nu M (PathEncoder W) ≤ E :=
  (le_mul_of_one_le_left (nu_nonneg p.one _) (path_register_one m l Q)).trans (p.encoder f W hw)

theorem PathCap.decoder (p : PathCap D m l g M E) (f : PathFrame D U Q) (hl : l ≤ g) :
    Nu M (PathDecoder m l f) ≤ E := by
  let _ : Nonempty U := ⟨f.u⟩
  have hh : 0 < Fintype.card D := f.card ▸ Fintype.card_pos
  have hu := zero_le_one.trans (dim_scale_one _ hh p.one)
  have hle : DimSeries m l (DimRate (Fintype.card D) M) ≤ DimSeries m g (DimRate (Fintype.card D) M) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hl _)) (fun _ _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
  refine (le_mul_of_one_le_left (nu_nonneg p.one _) (path_register_one m l Q)).trans
    (p.register Q f.q_card ?_)
  have he := dim_decode_nu (m := m) (l := l) (Q := Q) f.u p.one
  rw [f.card] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (dim_series_nonneg _ _ hu) hle 2) (sq_nonneg _))

theorem path_down_bound (f : PathFrame D U Q) (A : Super m D Unit Unit) (hM : 1 ≤ M)
    (p : PathCap D m l g (DimCd (Fintype.card D)*M) E) (hl : l ≤ g)
    (ha : Nu (DimCd (Fintype.card D)*(DimCd (Fintype.card D)*M)) A ≤ B) :
    Nu M (PathDown l f A) ≤ B * E := by
  have hb := (nu_nonneg (dim_cd_weight _ p.one) _).trans ha
  exact (path_down_cost f _ A hM).trans
    (mul_le_mul ha (p.decoder f hl) (nu_nonneg p.one _) hb)

end NoncommutingTargetRates
