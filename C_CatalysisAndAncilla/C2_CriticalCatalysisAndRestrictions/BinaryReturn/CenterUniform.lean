import CenterCriteria
import CenterFace

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {m : K → ℕ} {A : Chart K O} {t d p q δ : ℝ} {T : Sector I O} {E : Matrix I I ℂ}

structure Residual (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (T : Sector I O)
    (s : ℝ → ℝ) (h r d δ t : ℝ) : Prop where
  common : ∀ i,
    Piece X Y (T.D.up i t) (T.A.up i t) (T.B.up i t) ∧
    Piece X Y (T.D.down i t) (T.A.down i t) (T.B.down i t)
  cap : (r+r+r+d) • (1 : Matrix I I ℂ) ≤ 1 - ∑ i, (T.D.up i t + T.D.down i t)
  left : ScalarRow T.m T.A V (s t) h t
  right : ScalarRow T.m T.B V (s t-1) h t
  faceA : InFace V (mismatch T.m T.A U V s h t)
  faceB : InFace V (mismatch T.m T.B V V (fun x => s x-1) h t)
  boundA : ‖mismatch T.m T.A U V s h t‖ < δ
  boundB : ‖mismatch T.m T.B V V (fun x => s x-1) h t‖ < δ

def UniformRows (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (s : ℝ → ℝ) (u : ℕ → ℝ) :=
  ∀ t ∈ segment, ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ ∀ δ : ℝ, 0 < δ →
    ∃ W : Set ℝ, IsOpen W ∧ t ∈ W ∧
      ∀ᶠ n in atTop, ∃ T : Sector I O, T.regular W ∧
        ∀ x ∈ segment, x ∈ W → Residual X Y U V T s (u n) r d δ x

theorem UniformRows.nearby {u : ℕ → ℝ}
    (g : UniformRows X Y U V s u) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1) (pr : Probe X Y E p q) :
    Nearby X Y U V s u := by
  intro t ht
  obtain ⟨r,d,hr,hd,b⟩ := g t ht
  obtain ⟨δ,k,w⟩ := face_near p q hd hv tv
  obtain ⟨W,o,j,z⟩ := b δ k
  refine ⟨W,r,o,j,hr,?_⟩
  filter_upwards [z] with n e
  obtain ⟨T,v,y⟩ := e
  refine ⟨T,E,p,q,d,pr,v,?_⟩
  intro x m u
  have a := y x m u
  refine ⟨a.common,a.cap,a.left,a.right,w _ _ ?_ ?_ a.faceA a.faceB a.boundA a.boundB⟩
  · exact mismatch_hermitian _ _ _ hu hv fun i =>
      ⟨((a.common i).1.positive hx hy).1,((a.common i).2.positive hx hy).1⟩
  exact mismatch_hermitian _ _ _ hv hv fun i =>
      ⟨((a.common i).1.positive hx hy).2,((a.common i).2.positive hx hy).2⟩

end FlagSplice
