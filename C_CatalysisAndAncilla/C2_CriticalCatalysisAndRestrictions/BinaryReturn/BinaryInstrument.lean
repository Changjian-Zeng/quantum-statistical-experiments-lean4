import BinaryChoice

noncomputable section
namespace BinaryReturn
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers FlagCriteria
open AngleAssembly SlopeSufficiency
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- The auxiliary and the channel in this statement use the table itself. -/
def Realized (p : Table X Y U V) : Prop :=
  PureFlags p.a p.b (fun j => slot j (p.u j)) (fun j => slot j (p.v j)) ∧
  CommonChannel (X ⊗ₖ marked p.a p.u) (Y ⊗ₖ marked p.b p.v)
    (marked p.a p.u ⊗ₖ U) (marked p.b p.v ⊗ₖ V)

theorem realize (p : Table X Y U V) : Realized p := by
  have ne : Nonempty p.J := by
    by_contra h
    let _ : IsEmpty p.J := ⟨fun j => h ⟨j⟩⟩
    have q := p.ma
    simp at q
  obtain ⟨i⟩ := ne
  constructor
  · refine ⟨fun j => (p.ha j).le,fun j => (p.hb j).le,p.ma,p.mb,?_,?_,?_,
      ⟨i,p.ha i,p.hb i,by simp [slot_gram,p.nz i]⟩⟩
    · intro j k _ _
      by_cases h : j = k <;> simp [slot_gram,h,p.unitL]
    · intro j k _ _
      by_cases h : j = k <;> simp [slot_gram,h,p.unitR]
    intro j k _ _ h
    simp [slot_gram,h]
  let e : (I × p.J × Bool) ≃ ((I × Bool) × p.J) :=
    ⟨fun z => ((z.1,z.2.2),z.2.1),fun z => (z.1.1,z.2,z.1.2),fun _ => rfl,fun _ => rfl⟩
  let f := (Equiv.prodAssoc p.J Bool O).symm
  have r : CommonChannel (tagged p.a (input X p.u)) (tagged p.b (input Y p.v))
      (named p.a (output U p.u)) (named p.b (output V p.v)) :=
    ⟨p.J × p.J × p.R,inferInstance,taggedKraus p.K,tagged_tp p.K p.left.tp,
      tag_action _ _ _ _ p.left.act,tag_action _ _ _ _ p.right.act⟩
  exact channel_comp (channel_reindex e (tagged_input X p.a p.u) (tagged_input Y p.b p.v))
    (channel_comp r (channel_reindex f (named_output U p.a p.u) (named_output V p.b p.v)))

def Physical (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∃ p : Table X Y (blend d U V) V, Realized p

theorem physical_tables : Tables X Y U V ↔ Physical X Y U V := by
  constructor
  · intro h d hd t
    obtain ⟨p⟩ := h d hd t
    exact ⟨p,realize p⟩
  intro h d hd t
  obtain ⟨p,_⟩ := h d hd t
  exact ⟨p⟩

theorem physical_path (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Criterion X Y U V ↔ Physical X Y U V :=
  (physical_iff hx hy tx ty hu hv tu tv).symm.trans
    ((path_iff hx hy tx ty hu hv tu tv).trans ((path_tests hx hy tx ty tu tv).1.trans physical_tables))

theorem realize_at_accuracy (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (a : Criterion X Y U V) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d < ε ∧
      (blend d U V).PosSemidef ∧ (blend d U V).trace = 1 ∧
      (CFC.abs (blend d U V - U)).trace.re / 2 < ε ∧
      ∃ p : Table X Y (blend d U V) V, Realized p := by
  let d := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  have b : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have r : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨d,hd,b,r,(hu.smul (sub_nonneg.mpr b.le)).add (hv.smul hd.le),blend_trace tu tv d,?_,
    (physical_path hx hy tx ty hu hv tu tv).mp a d hd b⟩
  have v : blend d U V - U = d • V - d • U := by
    rw [blend,sub_smul,one_smul]
    abel
  have z := trace_abs_difference (hv.smul hd.le) (hu.smul hd.le)
  simp only [trace_smul,Complex.real_smul,Complex.ofReal_re,tu,tv,mul_one] at z
  rw [v]
  linarith only [z,r]

end BinaryReturn
