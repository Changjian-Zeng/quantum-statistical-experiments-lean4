import NxSheetRot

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


variable {A : ∀ n, Sq (Fin n → U ⊕ Q)} {L : Sq (Fin m → U ⊕ Q)} {q : ℕ}
local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))
local notation "R" => Register m l Q


variable [Fintype T] [DecidableEq T] [Nonempty T] {N s : ℕ}

omit [DecidableEq T] [Nonempty T] in
theorem sheet_child
    (hw : AlphaBounds (Fintype.card D₀) (Fintype.card T) μ C ρ r τ m l K g)
    (ht : 0 < τ)
    (hc : ∀ n, N ≤ n → ∀ l : ℕ, (l:ℝ) ≤ τ*n → HighChild V n l ⌊r*n⌋₊)
    (hm : 2*N ≤ m) (hs : s ≤ K) : HighChild V (m-s) l ⌊r*m⌋₊ := by
  have h₀ : (l:ℝ) ≤ τ*((m-s:ℕ):ℝ) := hw.width.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le_sub_left hs m)) ht.le)
  have h₁ : ⌊r*((m-s:ℕ):ℝ)⌋₊ ≤ ⌊r*m⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hw.recursive.le)
  intro a
  obtain ⟨F,hg,hz⟩ := hc _ (hw.child_length hm hs) _ h₀ a
  exact ⟨F,fun k => select_degree_mono h₁ (hg k),hz⟩

omit [Fintype T] [DecidableEq T] [Nonempty T] in
theorem sheet_vector (u : U) (w : HighPair P V) :
    ∃ x : D₀ → ℂ, star x ⬝ᵥ x = 1 ∧ ∀ i, V i *ᵥ x = x := by
  let x : D₀ → ℂ := Pi.single (Sum.inl u) 1
  have hx : P *ᵥ x = x := by
    ext i
    cases i <;> simp [x,mulVec,dotProduct,Pi.single_apply,Matrix.one_apply]
  refine ⟨x,by simp [x,dotProduct,Pi.single_apply],?_⟩
  intro i
  calc
    _ = V i *ᵥ P *ᵥ x := by rw [hx]
    _ = x := by rw [Matrix.mulVec_mulVec,w.common,hx]

theorem sheet_ready (u : U) (w : HighPair P V)
    (hu : 0 < μ) (hu' : μ ≤ 1) (hμ : μ • (1:Sq D₀) ≤ ExclusionMean (fun i => V i-P))
    (ht : 0 < τ)
    (hc : ∀ n, N ≤ n → ∀ l : ℕ, (l:ℝ) ≤ τ*n → HighChild V n l ⌊r*n⌋₊)
    (hm : 2*N ≤ m)
    (hw : AlphaBounds (Fintype.card D₀) (Fintype.card T) μ C ρ r τ m l K g)
    (h : Sheet V l g (C*((l:ℝ)+1)) A L) :
    RotAt u V m l ⌊ρ*m⌋₊ := by
  let _ : Nonempty D₀ := ⟨Sum.inl u⟩
  obtain ⟨H⟩ := count_selector hw.pos hw.half hw.fit (Fintype.card_fin m) hw.cost hu'
  have hg : (⌊r*m⌋₊:ℝ) ≤ r*m := Nat.floor_le (mul_nonneg hw.recursive.le (Nat.cast_nonneg _))
  obtain ⟨x,hx,hv⟩ := sheet_vector u w
  have hl (s : ℕ) (hs : K/3 ≤ s) (hs' : s ≤ K) :=
    high_layer w hu hu' hμ hw hs hg (sheet_child hw ht hc hm hs') x hx hv
  exact sheet_rot u w h hu.le H hw.rare (hl _ le_rfl (by omega)) (hl _ (by omega) le_rfl)
    (Nat.le_floor (hw.selector_degree H hg))

end NoncommutingTargetRates
