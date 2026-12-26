import RayDirection
import RayInfimum
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

open ExteriorPowers
variable {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def Resolves (c : L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ (X Y : Packet L), Nonempty X.D → Nonempty Y.D →
    ∀ (x : X.D → ℂ), star x ⬝ᵥ x = 1 → ∀ t : ℝ, 0 < t →
      Direction c (pairKernel X (amplified Y)) (paired (star x) (omega Y.D)) t →
      ∃ z : ℝ, z ∈ closure (Set.range (fun i => pureValue (M i X) (M i Y) x)) ∧ t*z ≤ 1

theorem resolves_of_bounds (m : ∀ i, Compatible (M i))
    (b : ∀ (X Y : Packet L), Nonempty X.D → Nonempty Y.D →
      ∀ x : X.D → ℂ, star x ⬝ᵥ x = 1 → ∀ t : ℝ, 0 < t →
        Direction c (pairKernel X (amplified Y)) (paired (star x) (omega Y.D)) t →
        ∃ d : ℕ, ∀ n : ℕ, 0 < n →
          ∃ i, (t * pureValue (M i X) (M i Y) x)^n ≤ ((n:ℝ)+1)^d) : Resolves c M := by
  intro X Y hx hy x unit t ht p
  obtain ⟨d,f⟩ := b X Y hx hy x unit t ht p
  refine limit_entry _ (fun i => ?_) ht d f
  rw [pure_value ((m i).pos X)]
  exact div_nonneg (mul_nonneg
    (Complex.nonneg_iff.mp (((m i).pos X).inv.posSemidef.dotProduct_mulVec_nonneg x)).1
    (Complex.nonneg_iff.mp ((m i).pos Y).posSemidef.trace_nonneg).1) (Nat.cast_nonneg _)

theorem pure_from_direction (h : Ordinary c g) (e : Expanding g) (q : Resolves c M) :
    PureTest c g M := by
  intro X Y hx hy
  obtain ⟨x,hx',p⟩ := pure_direction h e X
  obtain ⟨z,u,l⟩ := q X Y hx hy x hx' _ (div_pos ((radius_pos_iff h X).mpr hx)
    ((radius_pos_iff h Y).mpr hy)) (p Y hy)
  exact ⟨x,z,hx',u,l⟩

theorem peak_from_direction (h : Ordinary c g) (e : Expanding g)
    (m : ∀ i, Compatible (M i)) (q : Resolves c M) : CommonPeak c g M :=
  (peak_iff_dimension h m).mpr (dimension_of_pure h m (pure_from_direction h e q))

theorem blocks_from_peak [Nonempty Y.D] (h : Ordinary c g)
    (m : ∀ i, Compatible (M i)) (q : CommonPeak c g M) {a b : ℕ}
    (test : ∀ i, traceValue (M i) (∑ j,c j) X ^ a ≤ traceValue (M i) (∑ j,c j) Y ^ b) :
    g X ^ a ≤ g Y ^ b :=
  common_blocks h (fun i W => ((m i).pos W).posSemidef)
    (fun i => trace_law h.degree (m i)) q X Y a b test

end RayForms
#print axioms RayForms.Resolves
#print axioms RayForms.resolves_of_bounds
#print axioms RayForms.pure_from_direction
#print axioms RayForms.peak_from_direction
#print axioms RayForms.blocks_from_peak
