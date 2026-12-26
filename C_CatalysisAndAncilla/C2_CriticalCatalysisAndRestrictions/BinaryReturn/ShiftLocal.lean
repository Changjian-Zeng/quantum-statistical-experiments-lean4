import ShiftNear

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c γ : ℝ} {T : Matrix O O ℂ}
  {A B : Jet J O} {D : Jet J I} {z : J → ℝ} {u : ℝ → ℝ}

theorem Seed.solve (a : Model X Y E U V T p q α r δ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tv : V.trace = 1)
    (hc : 0 < c) (hg : 0 < γ) (hl : γ ≤ r) (f : Continuous u)
    (P : Seed X Y U V (u t) t p q α r δ c γ) :
    LocalSolution X Y T V u c t := by
  let good (x : ℝ) (z : P.J → ℝ) :=
    Valid P.A P.B U V z (u x) p q α r δ c γ ∧ (x = 0 ∨ x = 1 → x = t)
  have g : ∀ᶠ x in 𝓝 (t,P.z), good x.1 x.2 :=
    (P.near.neighborhood hc f).and ((continuous_fst.continuousAt (x:=(t,P.z))).eventually (same_endpoint t))
  obtain ⟨W,o,w,b⟩ := open_lattice (P:=good) hc P.nonneg g
  refine ⟨W,r,o,w,a.reserve,?_⟩
  filter_upwards [b] with n l
  let m := index c P.z n
  refine ⟨modify P.D P.A P.B V E p q u m (n+1) (mesh c n) c γ,E,p,q,r,a.probe,
    modify_regular P.D P.A P.B V E p q f m (n+1) (mesh c n) hc γ W,?_⟩
  intro x _ v
  obtain ⟨k,e⟩ := l x v
  refine modify_partial (u:=u) (t:=x) (m:=m) (U:=T)
    a.probe tx ty hv tv (mesh_mul c n) hc hg hl P.common P.cap k.drift ?_ ?_ ?_
  · by_cases j : x = 0 ∨ x = 1
    · have q := e j
      subst x
      change Boundary P.A V (lattice c P.z n) (u t) t
      rw [lattice_eq (P.fixed j)]
      exact P.start
    exact inner_boundary _ _ _ _ (fun k => j (Or.inl k)) (fun k => j (Or.inr k))
  · by_cases j : x = 0 ∨ x = 1
    · have q := e j
      subst x
      change Boundary P.B V (lattice c P.z n) (u t - 1) t
      rw [lattice_eq (P.fixed j)]
      exact P.finish
    exact inner_boundary _ _ _ _ (fun k => j (Or.inl k)) (fun k => j (Or.inr k))
  exact a.correct (z:=lattice c P.z n) (s:=u x) hx hy hu hv tv P.common P.inA P.inB k.left k.right

end SlopeSufficiency
