import PrivateAngle
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {I G H O F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]
    {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {N : ℕ} {ρ C t δ R : ℝ}
    {A : (i : Fin 2) → Matrix H (D i) ℂ} {X : (i : Fin 2) → Sq (D i)}
    {J : (i : Fin 2) → Matrix (D i) F ℂ} {B : Fin 2 → Sq O}
    {V : Matrix O F ℂ} {f : ℝ → ℝ}

theorem ungroup {a b : ℕ} {r : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r*a < b)
    (allRates : ∀ u : ℝ, 0 ≤ u → u < 1 →
      EventuallyFloor (plainBlocks (fcBlock Z a) (fcBlock Y b)) u) :
    EventuallyFloor (plainBlocks Z Y) r := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨u,low,up⟩ := exists_between ((div_lt_one bp).mpr hr')
  have rate := allRates u ((div_nonneg (by positivity) bp.le).trans low.le) up
  by_contra bad
  apply low.not_ge
  apply eventual_le_block_bound _ rate
  rintro _ ⟨n,m,hn,h,rfl⟩
  have phys : plainBlocks Z Y (n*a) (m*b) :=
    exact_trans (jdNest Z n a).2 (exact_trans h (jdNest Y m b).1)
  have na := Nat.mul_pos hn ha
  have e : (↑(m*b:ℕ):ℝ)/(n*a:ℕ) ≤ r :=
    le_of_not_gt fun g => bad (eventual_of_better_block
      (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)) na phys hr g)
  have ep := (div_le_iff₀ (by exact_mod_cast na : (0:ℝ) < (n*a:ℕ))).mp e
  push_cast at ep
  apply (div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n) bp).mpr
  linarith

structure CommonBlock (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N : ℕ) (C t : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O) (V : Matrix O F ℂ) : Prop where
  hn : 0 < N
  hC : 0 ≤ C
  ht : t < 0
  hx : ∀ i, IsQuantumState (X i)
  hb : ∀ i, IsQuantumState (B i)
  hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)
  hpost : Exact B (fcBlock Y N)
  ha : ∀ i, (A i)ᴴ * A i = 1
  hj : ∀ i, (J i)ᴴ * J i = 1
  hc : ∀ i j, A i * J i = A j * J j
  meet : ∀ x y, A 0 *ᵥ x = A 1 *ᵥ y → ∃ z, y = J 1 *ᵥ z
  hv : Vᴴ * V = 1
  rows : ∀ i, SpectralSupport (X i) (B i) (J i) V C t

theorem fix_angle (h : CommonBlock Z Y N C t A X J B V) :
    ∃ ρ, FixedBlock Z Y N ρ C t A X J B V := by
  obtain ⟨p,hp,pu,angle⟩ := private_angle (h.ha 0) (h.ha 1) (h.hj 0) (h.hj 1) h.meet
  exact ⟨p,h.hn,hp,pu,h.hC,h.ht,h.hx,h.hb,h.hpre,h.hpost,h.ha,h.hj,h.hc,angle,h.hv,h.rows⟩

theorem physical_rate [Nonempty G] {a b : ℕ} {r : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r*a < b)
    (hnz : fcBlock Z a 0 * fcBlock Z a 1 ≠ 0) (hny : fcBlock Y b 0 * fcBlock Y b 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (fcBlock Z a 0).mulVecLin ≤ LinearMap.range (fcBlock Z a 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (fcBlock Z a 1).mulVecLin ≤ LinearMap.range (fcBlock Z a 0).mulVecLin)
    (hcmp : AtCompare (fcBlock Z a) (fcBlock Y b) 1 1)
    (h : CommonBlock (fcBlock Z a) (fcBlock Y b) N C t A X J B V) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨p,k⟩ := fix_angle h
  exact ungroup hz hy ha hb hr hr' fun _ u v =>
    fixed_rate k (fcBlock_state hz a) (fcBlock_state hy b) hnz hny h₀ h₁ hcmp u v

end WindowBridge
#print axioms WindowBridge.ungroup
#print axioms WindowBridge.CommonBlock
#print axioms WindowBridge.fix_angle
#print axioms WindowBridge.physical_rate
