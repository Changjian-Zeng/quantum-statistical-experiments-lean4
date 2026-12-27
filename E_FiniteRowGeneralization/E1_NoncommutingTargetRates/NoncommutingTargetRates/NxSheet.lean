import NxLowMap
import NxSelect
import NxHighSelect
import NxIndBase
import NcFloorRange


namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
open LocalPolynomialInterpolation

open Filter
variable {T : Type} {V : T → Sq (U ⊕ Q)} {μ C ρ r τ β : ℝ}
local notation "D₀" => U ⊕ Q


omit [DecidableEq Q] in
theorem sheet_projection (w : HighPair P V)
    (hi : ∀ x, (∀ i, V i *ᵥ x = x) → P *ᵥ x = x) :
    Ortho (⨅ i, LinearMap.range (V i).mulVecLin) = P := by
  obtain ⟨hs,he,hr⟩ := ortho_spec (⨅ i, LinearMap.range (V i).mulVecLin)
  apply projection_unique hs he w.star w.idem
  rw [hr]
  ext x
  rw [Submodule.mem_iInf,floor_range_fixed w.idem]
  constructor
  · exact fun h => hi x (fun i => (floor_range_fixed (w.square i) _).mp (h i))
  intro h i
  apply (floor_range_fixed (w.square i) _).mpr
  calc
    _ = V i *ᵥ P *ᵥ x := by rw [h]
    _ = x := by rw [Matrix.mulVec_mulVec,w.common,h]

structure Sheet (V : T → Sq D₀) (l g : ℕ) (β : ℝ) (A : ∀ n, Sq (Fin n → D₀)) (L : Sq W) : Prop where
  star : ∀ S : Sx, (localTerm A S)ᴴ = localTerm A S
  norm : ∀ S : Sx, ‖localTerm A S‖ ≤ Real.exp β
  fixed : ∀ S : Sx, localTerm A S * OccupQ P S = localTerm A S
  comm : ∀ S J : Sx, Commute (localTerm A S) (Occup P J)
  deg : L ∈ degreeSpace D₀ m g
  constant : L * Tens m P = Tens m P
  legal : ∀ i, Tens m (V i) * L * RareProj (V i) m l = L * RareProj (V i) m l
  gram : Lᴴ * L - 1 = ∑ S : Sx with 0 < S.card ∧ S.card ≤ g, localTerm A S

omit [Fintype U] [Fintype Q] in
theorem sheet_extend (A : ∀ n, Sq (Fin n → D₀)) (ha : ∀ n, b < n → A n = 0) (hg : b ≤ g) :
    (∑ S : Sx with 0 < S.card ∧ S.card ≤ b, localTerm A S) =
      ∑ S : Sx with 0 < S.card ∧ S.card ≤ g, localTerm A S := by
  refine sum_subset ?_ ?_
  · intro S hs
    obtain ⟨hs',hp,hc⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs',hp,hc.trans hg⟩
  intro S hs hn
  have h : b < S.card := lt_of_not_ge fun e =>
    hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1,e⟩)
  change effLift S (localSort _) (A S.card) = _
  rw [ha _ h,eff_lift_zero]

theorem sheet_exists [Finite T] (w : HighPair P V)
    (hi : ∀ x, (∀ i, V i *ᵥ x = x) → P *ᵥ x = x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m l : ℕ, ∃ (A : ∀ n, Sq (Fin n → D₀)) (L : Sq (Fin m → D₀)),
      Sheet V l ⌈C*((l:ℝ)+1)⌉₊ (C*((l:ℝ)+1)) A L := by
  have hv (i : T) : Ortho (LinearMap.range (V i).mulVecLin) = V i := by
    obtain ⟨ha,he,hr⟩ := ortho_spec (LinearMap.range (V i).mulVecLin)
    exact projection_unique ha he (w.rows i) (w.square i) hr
  have ht := local_interpolation (fun i => LinearMap.range (V i).mulVecLin)
  simp only [sheet_projection w hi] at ht
  obtain ⟨C,hC,H⟩ := ht
  refine ⟨C,hC,?_⟩
  intro m l
  obtain ⟨b,B,A,hb,_,_,hz,_,ha,hl⟩ := H l
  have hg : 2*b ≤ ⌈C*((l:ℝ)+1)⌉₊ := Nat.cast_le.mp (hb.trans (Nat.le_ceil _))
  obtain ⟨_,hd,hp,_,_,hr,_,he⟩ := hl m
  have hs (S : Finset (Fin m)) := selector_term (A := A) w.idem (fun j => (ha j).2.1)
    (fun j => ⟨(ha j).2.2.1,(ha j).2.2.2.1⟩) S
  refine ⟨A,localSum B m,fun S => (hs S).1,
    fun S => (hs S).2.1.trans (ha _).2.2.2.2,fun S => (hs S).2.2.1,
    fun S => (hs S).2.2.2,select_degree_mono (by omega) hd,hp,?_,he.trans (sheet_extend A hz hg)⟩
  intro i
  simpa only [hv] using (hr i).1

end NoncommutingTargetRates
