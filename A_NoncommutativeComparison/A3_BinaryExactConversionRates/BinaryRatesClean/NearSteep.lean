import NearProfile
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

def NearSequence (c : L → ℝ) (g : Packet L → ℝ) : Prop :=
  ∃ (N : ℕ → ℝ) (b η C : ℝ), 0 < b ∧ 0 < η ∧ Tendsto N atTop atTop ∧
    ∀ n, 0 < N n ∧ Near c g (N n) b η C

theorem near_steep (h : Ordinary c g) (p : NearSequence c g) :
    ∃ d : ℝ, 1 ≤ d ∧ Steep c g d := by
  obtain ⟨N,b,η,C,hb,he,hn,hp⟩ := p
  let D := max 0 ((1+(C+η))/(b/4)^2) + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos (le_max_left _ _) one_pos
  have gap : 1+(C+η) < D*(b/4)^2 :=
    (div_lt_iff₀ (by positivity : 0 < (b/4)^2)).mp
      ((le_max_right _ _).trans_lt (lt_add_one _))
  choose ψ v r using fun n => near_profile h (hp n).1 hb he hd gap (hp n).2
  exact select_steep h v hn r

theorem universal_signed (h : Ordinary c g) (p : NearSequence c g) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ (W : Packet L) [Nonempty W.D] (J : Type) [Fintype J] [Nonempty J]
      (u : J → Branch W) (σ b : J → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
      (∑ i, σ i • (u i).gram) = 1 → (∀ i, 0 < (u i).val c g) → (∀ i, 0 < b i) →
      (∀ i, (u i).gram ≤ b i • (1:Sq W.D)) →
      symRadius c g W ^ d⁻¹ ≤ signedSum (fun i => (u i).val c g) b d := by
  obtain ⟨d,hd,s⟩ := near_steep h p
  have pos := zero_lt_one.trans_le hd
  refine ⟨d,hd,?_⟩
  intro W ne J fi nj u σ b hs eq ha hb le
  apply signed_root (sym_nonneg h _) ha hb pos
  exact signed_control (Y:=W) h pos s (fun i => (u i).gram) σ _ b
    (fun i => Matrix.posSemidef_conjTranspose_mul_self _) hs eq ha hb
    (fun i => envelope_branch h (u i)) le

end RayForms
#print axioms RayForms.NearSequence
#print axioms RayForms.near_steep
#print axioms RayForms.universal_signed
