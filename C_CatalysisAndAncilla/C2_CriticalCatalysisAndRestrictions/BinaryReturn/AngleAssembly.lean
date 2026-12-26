import TiltExact

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000

open FlagSlopes FlagCompletion AngleExtension


variable {I O H G R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype R]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {A B : Matrix H H ℂ}
    {D E : Matrix G G ℂ} {s C : ℝ} {h : R → ℝ}


def Relative (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ C : ℝ, 1 < C → ∀ s ∈ FlagSplice.segment,
    Nonempty (Estimate X Y (blend d U V) V s C)

def LocalTests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ s : ℝ, Nonempty (Local X Y (blend d U V) V s)

theorem loosen (p : Local X Y U V s) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (hc : 1 ≤ C) : Nonempty (Estimate X Y U V s C) := by
  refine ⟨⟨p.J,p.R,p.a,p.u,p.v,p.K,p.move,p.pos,p.mass,p.unitL,p.unitR,p.nz,p.tp,?_,?_⟩⟩
  · intro k
    rw [p.left.column]
    exact le_smul_of_one_le_left
      ((((posSemidef_vecMulVec_self_star _).kronecker hu).smul (p.pos k).le).nonneg) hc
  intro k
  rw [p.right.column]
  exact le_smul_of_one_le_left
    ((((posSemidef_vecMulVec_self_star _).kronecker hv).smul (p.pos k).le).nonneg) hc

theorem relative_of_local (hu : U.PosSemidef) (hv : V.PosSemidef)
    (g : LocalTests X Y U V) : Relative X Y U V := by
  intro d hd b C hc s _
  exact (g d hd b s).elim fun p =>
    loosen p ((hu.smul (sub_nonneg.mpr b.le)).add (hv.smul hd.le)) hv hc.le

omit [Fintype O] [DecidableEq O] in
theorem blend_identity {d t : ℝ} (l : t < 1) (U V : Matrix O O ℂ) :
    blend t (blend ((d-t)/(1-t)) U V) V = blend d U V := by
  have e := (sub_pos.mpr l).ne'
  simp only [blend,smul_add,smul_smul]
  rw [mul_sub,mul_one,mul_div_cancel₀ _ e]
  module

/-- Independent local instruments may overshoot both outputs by an arbitrarily small
relative amount. No joint modulus of continuity in the slope is required. -/
theorem assemble_path (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (e : ¬ Nested X Y)
    (g : Relative X Y U V) : Path X Y U V := by
  obtain ⟨θ,F,f⟩ := detect_exists hx (FlagPowers.cross_pair e).1
  obtain ⟨η,L,l⟩ := detect_exists hy (FlagPowers.cross_pair e).2
  intro d hd b
  let c := 1-d/2
  have sc : c < 1 := by unfold c; linarith
  have hc : 0 < c := by unfold c; linarith
  let t := max (1-c-(1-c)/2*θ) (1-c-(1-c)/2*η)
  have a : t < 1-c := max_lt
    (sub_lt_self _ (mul_pos (half_pos (sub_pos.mpr sc)) f.pos))
    (sub_lt_self _ (mul_pos (half_pos (sub_pos.mpr sc)) l.pos))
  have dt : t < d := a.trans (by unfold c; linarith)
  have tt := dt.trans b
  let w := (d-t)/(1-t)
  have hw : 0 < w := div_pos (sub_pos.mpr dt) (sub_pos.mpr tt)
  have sw : w < 1 := (div_lt_one (sub_pos.mpr tt)).mpr (by linarith)
  let C := √((1-t)/c)
  have k : 1 < C := by
    have a' : 1 < (1-t)/c := by rw [lt_div_iff₀ hc]; linarith
    simpa only [C,Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one a'
  have m : c*(C*C) = 1-t := by
    rw [show C*C = (1-t)/c from Real.mul_self_sqrt (div_pos (sub_pos.mpr tt) hc).le,
      mul_div_cancel₀ _ hc.ne']
  have ha := (hu.smul (sub_nonneg.mpr sw.le)).add (hv.smul hw.le)
  have tw : (blend w U V).trace = 1 := by
    simp only [blend,trace_add,trace_smul,tu,tv,← add_smul,sub_add_cancel,one_smul]
  have z := estimate_limit hx hy ha hv k (g w hw sw C k)
  have y := reserve tx ty hv tw tv z hc.le sc m f l (le_max_left _ _) (le_max_right _ _)
  rwa [show blend t (blend w U V) V = blend d U V from blend_identity tt _ _] at y

theorem crossing_test (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (e : ¬ Nested X Y) :
    (Extended (Pure X Y) U V ↔ Relative X Y U V) ∧
    (Extended (Pure X Y) U V ↔ LocalTests X Y U V) ∧
    (Relative X Y U V ↔ Path X Y U V) := by
  have a : Extended (Pure X Y) U V → LocalTests X Y U V :=
    crossing_trials hx hy e tx ty hu hv tu tv
  have b := relative_of_local (X:=X) (Y:=Y) hu hv
  have k := assemble_path hx hy tx ty hu hv tu tv e
  have m := extended_of_path (X:=X) (Y:=Y) hu hv tu tv
  exact ⟨⟨b ∘ a,m ∘ k⟩,⟨a,m ∘ k ∘ b⟩,⟨k,b ∘ a ∘ m⟩⟩

#print axioms finite_schedule
#print axioms stock
#print axioms estimate_limit
#print axioms complete_channel
#print axioms assemble_path
#print axioms crossing_test

end AngleAssembly