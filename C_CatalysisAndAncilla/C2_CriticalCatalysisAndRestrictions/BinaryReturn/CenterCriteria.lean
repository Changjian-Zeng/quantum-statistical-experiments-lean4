import CenterActive
import CenterRegular

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {m : K → ℕ} {A : Chart K O} {t d p q : ℝ} {T : Sector I O} {E : Matrix I I ℂ}

/-- The same probe is used for every point of a given neighborhood. -/
def Nearby (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (s : ℝ → ℝ) (u : ℕ → ℝ) :=
  ∀ t ∈ segment, ∃ (W : Set ℝ) (r : ℝ), IsOpen W ∧ t ∈ W ∧ 0 < r ∧
    ∀ᶠ n in atTop, ∃ (T : Sector I O) (E : Matrix I I ℂ) (p q d : ℝ),
      Probe X Y E p q ∧ T.regular W ∧
      ∀ x ∈ segment, x ∈ W → Partial X Y U V T s (u n) r d p q x

theorem Nearby.solve {u : ℕ → ℝ} (a : Nearby X Y U V s u) (hs : Continuous s)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hv : V.PosSemidef) (tv : V.trace = 1) :
    neighborhoods X Y U V s u := by
  intro t ht
  obtain ⟨W,r,o,k,b,p⟩ := a t ht
  refine ⟨W,r,o,k,b,?_⟩
  filter_upwards [p] with n h
  obtain ⟨T,E,p,q,d,pr,v,w⟩ := h
  exact ⟨T.restore U V s (u n) d,v.restore hs _ _ _ _,
    fun x g m => (w x g m).restore pr tx ty hv tv⟩

def CenterTests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∃ (s : ℝ → ℝ) (u : ℕ → ℝ), Continuous s ∧ Tendsto u atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < u n) ∧ Nearby X Y U V s u

theorem CenterTests.localize (a : CenterTests X Y U V)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hv : V.PosSemidef) (tv : V.trace = 1) :
    LocalTests X Y U V := by
  obtain ⟨s,u,hs,lim,p,q⟩ := a
  exact ⟨s,u,hs,lim,p,q.solve hs tx ty hv tv⟩

theorem centered_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) (p : CenterTests X Y U V) :
    HasClassicalReturn X Y U V :=
  local_return hx hy ne tx ty tu tv hv (p.localize tx ty hv tv)

open FlagMixture

def CenterPath (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∀ d : ℝ, 0 < d → d < 1 → CenterTests X Y (blend d U V) V

theorem centered_path (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : CenterPath X Y U V) :
    (∀ d : ℝ, 0 < d → d < 1 → HasClassicalReturn X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V ∧ Extended (Pure X Y) U V ∧
    ∀ t, WeakAt X Y U V V t :=
  neighborhood_return hx hy ne tx ty hu hv tu tv fun d hd b =>
    (p d hd b).localize tx ty hv tv

end FlagSplice
