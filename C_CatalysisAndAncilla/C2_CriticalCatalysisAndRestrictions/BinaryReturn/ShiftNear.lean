import ShiftGrid
import ShiftDefect

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c γ : ℝ} {T : Matrix O O ℂ}
  {A B : Jet J O} {D : Jet J I} {z : J → ℝ} {u : ℝ → ℝ}

structure Valid (A B : Jet J O) (U V : Matrix O O ℂ) (z : J → ℝ)
    (s p q α r δ c γ : ℝ) : Prop where
  drift : between p q r (A.flow z s c γ) (B.flow z (s-1) c γ)
  left : ‖localError A U V α z s‖ < δ
  right : ‖localError B V V α z (s-1)‖ < δ

structure Seed (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (s t p q α r δ c γ : ℝ) where
  J : Type
  [finite : Fintype J]
  z : J → ℝ
  D : Jet J I
  A : Jet J O
  B : Jet J O
  nonneg : ∀ i, 0 ≤ z i
  common : raw X Y D A B
  cap : (r+r+r+r+r+r) • (1 : Matrix I I ℂ) ≤ 1 - D.total
  inA : SupportedBy A (U+V)
  inB : SupportedBy B V
  near : Valid A B U V z s p q α r δ c γ
  fixed : t = 0 ∨ t = 1 → ∀ i, z i = c
  start : Boundary A V z s t
  finish : Boundary B V z (s-1) t

attribute [instance] Seed.finite

omit [DecidableEq O] in
theorem error_cont {Z : Type} [TopologicalSpace Z] {v : Z → ℝ} {w : Z → J → ℝ}
    (A : Jet J O) (U V : Matrix O O ℂ) (α : ℝ)
    (a : Continuous v) (b : Continuous w) :
    Continuous (fun x => localError A U V α (w x) (v x)) := by
  have h : Continuous (center V) := by unfold center trace; fun_prop
  exact continuous_const.sub (h.comp (A.output_cont a b))

theorem Valid.neighborhood (hc : 0 < c) (hu : Continuous u)
    (w : Valid A B U V z (u t) p q α r δ c γ) :
    ∀ᶠ x in 𝓝 (t,z), Valid A B U V x.2 (u x.1) p q α r δ c γ := by
  have a : Continuous (fun x : ℝ × (J → ℝ) => u x.1) := hu.comp continuous_fst
  have b : Continuous (fun x : ℝ × (J → ℝ) => u x.1-1) := a.sub continuous_const
  have l := w.drift.eventually
    ((A.flow_cont a continuous_snd hc γ).continuousAt (x:=(t,z))).tendsto
    ((B.flow_cont b continuous_snd hc γ).continuousAt (x:=(t,z))).tendsto
  have v := (error_cont A U V α a continuous_snd).norm.continuousAt
    (x:=(t,z)) |>.eventually (gt_mem_nhds w.left)
  have y := (error_cont B V V α b continuous_snd).norm.continuousAt
    (x:=(t,z)) |>.eventually (gt_mem_nhds w.right)
  filter_upwards [l,v,y] with x i j k
  exact ⟨i,j,k⟩

theorem same_endpoint (t : ℝ) :
    ∀ᶠ x in 𝓝 t, x = 0 ∨ x = 1 → x = t := by
  have e (y : ℝ) : ∀ᶠ x in 𝓝 t, x = y → x = t := by
    by_cases h : t = y
    · exact Eventually.of_forall fun x g => g.trans h.symm
    filter_upwards [eventually_ne_nhds h] with x g
    exact fun e => (g e).elim
  filter_upwards [e 0,e 1] with x a b
  exact fun h => h.elim a b

def LocalSolution (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (u : ℝ → ℝ) (c t : ℝ) :=
  ∃ (W : Set ℝ) (r : ℝ), IsOpen W ∧ t ∈ W ∧ 0 < r ∧
    ∀ᶠ n in atTop, ∃ (T : Sector I O) (E : Matrix I I ℂ) (p q d : ℝ),
      Probe X Y E p q ∧ T.regular W ∧
      ∀ x ∈ FlagSplice.segment, x ∈ W → Partial X Y U V T u (mesh c n) r d p q x

end SlopeSufficiency
