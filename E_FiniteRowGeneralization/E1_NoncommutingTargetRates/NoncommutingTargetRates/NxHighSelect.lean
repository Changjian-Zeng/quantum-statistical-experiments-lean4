import NxHigh
import NxSelectTest

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

variable [Nonempty D] [Fintype T] [DecidableEq T] [Nonempty T]
    {C ρ r τ b : ℝ} {K g₀ : ℕ}

def HighLayer (P : Sq D) (V : T → Sq D) (m s l g : ℕ) (η : ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.card = s → ∀ E : Sq (Fin m → D), SlotsOn S E → Eᴴ = E → ‖E-1‖ ≤ η →
    HighBranch P V S l g E

theorem high_layer (w : HighPair P V) (hu : 0 < μ) (hu' : μ ≤ 1)
    (hμ : μ • (1:Sq D) ≤ ExclusionMean (fun i => V i-P))
    (hw : AlphaBounds (Fintype.card D) (Fintype.card T) μ C ρ r τ m l K g₀)
    (hs : K/3 ≤ s) (hg : (g:ℝ) ≤ r*m) (h : HighChild V (m-s) l g)
    (x : D → ℂ) (hx : star x ⬝ᵥ x = 1) (hv : ∀ i, V i *ᵥ x = x) :
    HighLayer P V m s l g (Real.exp (-μ*s/8)) := by
  have hb : ((0:ℕ):ℝ) ≤ r*m := by simpa using mul_nonneg hw.recursive.le (Nat.cast_nonneg m)
  intro S hS E hE ha hd
  exact high_branch w hu' hμ S hS (hw.hit hu.le hs) h x hx hv E hE ha hd
    (hw.small (Nat.sub_le _ _) hs hg hb (by simp) (le_refl _))

omit [Nonempty D] [Fintype T] [DecidableEq T] [Nonempty T] in
theorem HighLayer.main (h : HighLayer P V m (K/3) l g (Real.exp (-μ*((K/3:ℕ):ℝ)/8)))
    (g₀ : ℕ) (A : Finset (Fin m) × Finset (Fin m) → Sq W) (hs : S.card = K/3) :
    HighBranch P V S l g (SelectMain K g₀ A S) := by
  rw [select_main_top K g₀ A S hs.ge]
  apply h S hs 1 _ conjTranspose_one
  · rw [sub_self,norm_zero]
    exact (Real.exp_pos _).le
  exact (degree_slots _ _).mpr ⟨1,(slotEmbed_one S).symm⟩

omit [Fintype T] [DecidableEq T] [Nonempty T] in
theorem HighLayer.test (h : HighLayer P V m K l g (Real.exp (-μ*K/8)))
    (H : CountSelector (Fin m) m K g₀ b μ)
    (A : Finset (Fin m) × Finset (Fin m) → Sq W)
    (ha : ∀ x ∈ countPairs univ (K/3) g₀, IsSelfAdjoint (A x))
    (hn : ∀ x ∈ countPairs univ (K/3) g₀, ‖A x‖ ≤ Real.exp b)
    (hs : ∀ x ∈ countPairs univ (K/3) g₀, SlotsOn x.2 (A x))
    (hu : 0 ≤ μ) (J : CountBlock (Fin m) K) (i : CountIndex (countPairs J.val (K/3) g₀)) :
    HighBranch P V J.val l g (SelectTest K g₀ b μ A J.val i) := by
  obtain ⟨hE,hE',hE''⟩ := select_test_bound H A ha hn hs hu J i
  exact h J.val (mem_powersetCard.mp J.property).2 _ hE hE' hE''

end NoncommutingTargetRates
