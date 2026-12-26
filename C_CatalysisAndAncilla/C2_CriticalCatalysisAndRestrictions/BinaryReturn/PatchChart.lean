import PatchReturn
import PatchCap

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


variable {m : J → ℕ} {A B : Chart J O} {D : Chart J I} {r h ε : ℝ}

def SameMap (X Y : Matrix I I ℂ) (h : ℝ) (m : J → ℕ)
    (D : Chart J I) (A B : Chart J O) :=
  ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Piece X Y (D.up i t) (A.up i t) (exp ((m i:ℝ)*h) • B.up i t) ∧
    Piece X Y (D.down i t) (A.down i t) (exp (-(m i:ℝ)*h) • B.down i t)

def Target (m : J → ℕ) (A : Chart J O) (U V : Matrix O O ℂ) :=
  (∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, (center V (A.up i t) + center V (A.down i t))) = center V U) ∧
  (∀ i, 0 < m i → center V (A.up i 0) = 0 ∧ center V (A.down i 1) = 0)

omit [DecidableEq I] [DecidableEq O] in
theorem Piece.effect {E : Matrix I I ℂ} (p : Piece X Y E U V) : 0 ≤ E := by
  obtain ⟨R,f,K,rfl,_,_⟩ := p
  exact Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self _).nonneg

omit [Fintype J] [DecidableEq I] [DecidableEq O] in
theorem SameMap.support (p : SameMap X Y h m D A B) : Supported D :=
  fun i t ht => ⟨(p i t ht).1.effect,(p i t ht).2.effect⟩

omit [Fintype J] [DecidableEq I] [DecidableEq O] in
theorem SameMap.table (p : SameMap X Y h m D A B) (n : ℕ) :
    Table X Y h m (D.sample n) (A.sample n) (B.sample n) :=
  ⟨fun i _ => (p i _ (position_mem _)).1,fun i _ => (p i _ (position_mem _)).2⟩

omit [DecidableEq O] in
theorem Target.delivery (p : Target m A U V) :
    ∀ᶠ n in atTop, Delivery n m (A.sample n) U V := by
  have g : ∀ᶠ n in atTop, ∀ i, 3 * m i ≤ n :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [g] with n hn
  intro k hk
  refine ⟨p.1 _ (position_mem _),?_,?_⟩
  · intro i hi
    change center V (A.up i (parameter n k)) = 0
    rw [parameter_left (hn i) hi]
    exact (p.2 i (by omega)).1
  intro i hi
  change center V (A.down i (parameter n k)) = 0
  rw [parameter_right (hn i) hi hk]
  exact (p.2 i (by omega)).2

theorem chart_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (hv : V.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {J : Type} [Fintype J] {m : J → ℕ}
      {D : Chart J I} {A B : Chart J O} {f : ℝ → ℝ} {h r : ℝ},
      Continuous f → D.smooth → A.smooth → B.smooth → 0 < r → |exp h-1| < ε →
      SameMap X Y h m D A B →
      (∀ t ∈ Set.Icc (0:ℝ) 1, (r+r+r) • (1 : Matrix I I ℂ) ≤ 1 - inputEffect D m f t) →
      Equilibrium f m A → Equilibrium (fun t => f t-h) m B →
      Target m A U V → Target m B V V → HasClassicalReturn X Y U V := by
  obtain ⟨ε,he,s⟩ := splice hx hy ne tx ty tu tv hv
  refine ⟨ε,he,?_⟩
  intro J fj m D A B f h r hf hd ha hb hr hh p b ax ay ta tb
  obtain ⟨n,c,a,l,u⟩ := ((capacity_limit hf hd p.support hr b).and
    ((tilt_close hf ha hb ax ay hr he hh).and (ta.delivery.and tb.delivery))).exists
  exact s (p.table n) (weight_pos f n) hr.le c l u fun k hk =>
    a ⟨k,by omega⟩

end FlagSplice
