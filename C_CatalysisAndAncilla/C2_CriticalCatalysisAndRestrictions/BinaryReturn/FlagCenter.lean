import CenterUniform
import CenterExclusive

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}

open FlagMixture

theorem uniform_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1)
    {u : ℕ → ℝ} (hs : Continuous s) (lim : Tendsto u atTop (𝓝 0))
    (p : ∀ᶠ n in atTop, 0 < u n) (g : UniformRows X Y U V s u) :
    HasClassicalReturn X Y U V := by
  obtain ⟨E,l,k,a⟩ := probe_exists hx hy ne tx ty
  exact centered_return hx hy ne tx ty tu tv hv
    ⟨s,u,hs,lim,p,g.nearby hx hy hu hv tv a⟩

def UniformPath (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∀ d : ℝ, 0 < d → d < 1 →
    ∃ (s : ℝ → ℝ) (u : ℕ → ℝ), Continuous s ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < u n) ∧ UniformRows X Y (blend d U V) V s u

theorem uniform_path (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : UniformPath X Y U V) :
    (∀ d : ℝ, 0 < d → d < 1 → HasClassicalReturn X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V ∧ Extended (Pure X Y) U V ∧
    ∀ t, WeakAt X Y U V V t := by
  obtain ⟨E,l,k,a⟩ := probe_exists hx hy ne tx ty
  apply centered_path hx hy ne tx ty hu hv tu tv
  intro d hd b
  have h : (blend d U V).PosSemidef :=
    (hu.smul (sub_nonneg.mpr b.le)).add (hv.smul hd.le)
  obtain ⟨s,u,hs,lim,k,z⟩ := p d hd b
  exact ⟨s,u,hs,lim,k,z.nearby hx hy h hv tv a⟩

theorem exclusive_probe (hx : X.PosSemidef) (a : Exclusive X Y) :
    ∃ (p : ℝ) (E : Matrix I I ℂ), Probe X Y E p 0 ∧ 0 < p ∧ p < 1 := by
  obtain ⟨p,E,z⟩ := detect_exists hx a
  exact ⟨p,E,⟨z.good.nonneg,z.cap,z.pos,z.left,by simpa using z.right⟩,z.pos,z.small⟩

#print axioms centered_return
#print axioms centered_path
#print axioms uniform_return
#print axioms uniform_path
#print axioms exclusive_probe
#print axioms exclusive_near

end FlagSplice
