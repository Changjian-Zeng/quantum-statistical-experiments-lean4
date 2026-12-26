import CoverCompact

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}

open FlagMixture

def LocalTests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∃ (s : ℝ → ℝ) (u : ℕ → ℝ), Continuous s ∧ Tendsto u atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < u n) ∧ neighborhoods X Y U V s u

omit [DecidableEq O] in
theorem LocalTests.lattice (l : LocalTests X Y U V) : LatticeRows X Y U V := by
  obtain ⟨s,u,hs,lim,p,a⟩ := l
  obtain ⟨r,hr,g⟩ := a.globalize
  intro ε he
  have v : Tendsto (fun n => |exp (u n)-1|) atTop (𝓝 0) := by
    simpa using (lim.rexp.sub_const 1).abs
  obtain ⟨n,q,b,T,d,h,k,j⟩ := (p.and ((v.eventually (gt_mem_nhds he)).and g)).exists
  exact ⟨T.J,T.finite,T.m,T.D,T.A,T.B,s,u n,r,hs,d,h,k,hr,q,b,
    fun i t ht => (j t ht).common i,fun t ht => (j t ht).cap,
    local_rows (fun t ht => (j t ht).left),local_rows (fun t ht => (j t ht).right)⟩

theorem local_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) (p : LocalTests X Y U V) :
    HasClassicalReturn X Y U V :=
  lattice_return hx hy ne tx ty tu tv hv p.lattice

def LocalPath (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∀ d : ℝ, 0 < d → d < 1 → LocalTests X Y (blend d U V) V

theorem neighborhood_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : LocalPath X Y U V) :
    (∀ d : ℝ, 0 < d → d < 1 → HasClassicalReturn X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V ∧ Extended (Pure X Y) U V ∧
    ∀ t, WeakAt X Y U V V t :=
  path_return hx hy ne tx ty hu hv tu tv fun d hd b => (p d hd b).lattice

end FlagSplice
