import PatchTilt

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


variable {m : J → ℕ} {s : ℝ → ℝ} {A B : Chart J O} {D : Chart J I} {r h : ℝ}

def LocalRows (s : ℝ → ℝ) (h : ℝ) (m : J → ℕ) (A : Chart J O)
    (U V : Matrix O O ℂ) :=
  ZeroMoment s h m A ∧ Endpoint (fun t => s t*h) m A ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, center V
    (∑ i, (exp ((m i:ℝ)*(s t*h)) • A.up i t + exp (-(m i:ℝ)*(s t*h)) • A.down i t))
      = center V U) ∧
  ∀ i, 0 < m i → center V (A.up i 0) = 0 ∧ center V (A.down i 1) = 0

omit [DecidableEq O] in
theorem LocalRows.normalize (p : LocalRows s h m A U V) (hh : 0 < h) :
    Equilibrium (fun t => s t*h) m (A.tilted m (fun t => s t*h)) ∧
      Target m (A.tilted m (fun t => s t*h)) U V := by
  refine ⟨p.1.equilibrium hh p.2.1,?_,?_⟩
  · intro t ht
    have u := p.2.2.1 t ht
    simp only [center_sum,center_add] at u
    exact u
  intro i hi
  obtain ⟨a,b⟩ := p.2.2.2 i hi
  simp only [Chart.tilted,center_mul,a,b,smul_zero,and_self]

theorem slope_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {J : Type} [Fintype J] {m : J → ℕ}
      {D : Chart J I} {A B : Chart J O} {s : ℝ → ℝ} {h r : ℝ},
      Continuous s → D.smooth → A.smooth → B.smooth → 0 < r → 0 < h → |exp h-1| < ε →
      Common X Y D A B →
      (∀ t ∈ Set.Icc (0:ℝ) 1, (r+r+r) • (1 : Matrix I I ℂ) ≤
        1 - ∑ i, (D.up i t + D.down i t)) →
      LocalRows s h m A U V → LocalRows (fun t => s t-1) h m B V V →
      HasClassicalReturn X Y U V := by
  obtain ⟨ε,he,a⟩ := chart_return hx hy ne tx ty tu tv hv
  refine ⟨ε,he,?_⟩
  intro J fj m D A B s h r hs hd ha hb hr hh e p g x y
  let f := fun t => s t * h
  have hf : Continuous f := hs.mul continuous_const
  have v : (fun t => (s t-1)*h) = (fun t => f t-h) := by
    ext t
    simp [f,sub_mul]
  obtain ⟨l,k⟩ := x.normalize hh
  obtain ⟨u,w⟩ := y.normalize hh
  rw [v] at u w
  refine a hf (hd.tilted m hf) (ha.tilted m hf) (hb.tilted m (hf.sub continuous_const))
    hr e (p.tilt f h m) ?_ l u k w
  intro t ht
  rw [input_tilt]
  exact g t ht

end FlagSplice
