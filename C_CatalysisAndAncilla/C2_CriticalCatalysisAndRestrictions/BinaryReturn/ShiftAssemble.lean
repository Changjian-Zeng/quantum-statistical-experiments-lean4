import ShiftEnds
import ShiftEnter
import ShiftLocal

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c : ℝ} {T : Matrix O O ℂ}

theorem Model.path (a : Model X Y E U V T p q α r δ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (w : ∀ s, WeakAt X Y U V V s) (ne : X ≠ Y) :
    CenterTests X Y T V := by
  obtain ⟨hr,β,hb,k,l⟩ := a.dilate
  obtain ⟨G,g⟩ := endpoint_piece hx hy ne tx ty hu hv w a.reserve hr
  obtain ⟨c,hc,e,f⟩ := shift_exists p q (show 1 < 1+r by linarith only [a.reserve])
  obtain ⟨S,_,z⟩ := small_shift hb l G hc
  let u : ℝ → ℝ := fun t => (2*t-1)*S
  have o : Continuous u := by unfold u; fun_prop
  have enter (t : ℝ) :
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ r ∧ Nonempty (Seed X Y U V (u t) t p q α r δ c γ) := by
    by_cases i : t = 0
    · rw [i,show u 0 = -S by unfold u; ring]
      exact a.lower tx ty hu hv tu tv hc e hb k g z
    by_cases j : t = 1
    · rw [j,show u 1 = S by unfold u; ring]
      exact a.upper tx ty hu hv tu tv hc e f hb k g z
    exact a.interior hy hu hv tx ty tu tv (w _) hc e i j
  refine ⟨u,mesh c,o,mesh_limit c,Eventually.of_forall (mesh_pos hc),?_⟩
  intro t _
  obtain ⟨γ,hγ,b,⟨P⟩⟩ := enter t
  exact P.solve a hx hy hu hv tx ty tv hc hγ b o

theorem weak_center_path (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (ne : X ≠ Y) (w : ∀ s, WeakAt X Y U V V s) :
    CenterPath X Y U V := by
  have l := weak_ratio hx hy tx ty w
  intro d hd b
  obtain ⟨E,p,q,α,r,δ,a⟩ := model_exists hx hy ne tx ty hu hv tu tv l hd b
  exact a.path hx hy tx ty hu hv tu tv w ne

theorem weak_return (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (w : ∀ s, WeakAt X Y U V V s) :
    (∀ d : ℝ, 0 < d → d < 1 → HasClassicalReturn X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V := by
  by_cases ne : X = Y
  · subst Y
    have h := weak_equal hx tx hu hv tu tv (w 0)
    subst U
    have k := constant_channel tx tx hv tv
    constructor
    · intro d _ _
      rwa [blend,← add_smul,sub_add_cancel,one_smul]
    apply (classical_iff hv tv).mpr
    exact fun δ hδ => ⟨V,hv,tv,by simpa using hδ.le,k⟩
  have h := centered_path hx hy ne tx ty hu hv tu tv
    (weak_center_path hx hy tx ty hu hv tu tv ne w)
  exact ⟨h.1,h.2.1⟩

end SlopeSufficiency
