import PulsePhysicalProfile
import PulsePowers
import PulseShorting

noncomputable section
namespace QuantumCommon
open LieMemory Matrix BlockDiagMemory Filter Topology NormedSpace Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

theorem pulse_domain_connected : IsPreconnected (verticalStrip (-1) 1) :=
  ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).isPreconnected

theorem pulse_domain_axis (t : ℝ) : t * Complex.I ∈ verticalStrip (-1) 1 := by
  simp [verticalStrip]

theorem pulse_domain_contains : verticalStrip 0 1 ⊆ verticalStrip (-1) 1 :=
  fun _ hz => ⟨neg_one_lt_zero.trans hz.1,hz.2⟩

variable {J : Type} [Fintype J] [DecidableEq J] (f : PulseEnvelope J)
  {d e b n m : ℕ} [NeZero d] [NeZero e]
  {P : J → Space d} {Q : J → Space e}

def pulseReversible (P : J → Space d) (Q : J → Space e) (n m : ℕ) : Prop :=
  ∃ Φ : CPTPMap (Word d n) (Word e m), ∃ Ψ : CPTPMap (Word e m) (Word d n),
  ∀ i, Φ.apply (tensorPowerMat (P i) n) = tensorPowerMat (Q i) m ∧
       Ψ.apply (tensorPowerMat (Q i) m) = tensorPowerMat (P i) n

/-- The given channel may use a singular auxiliary. The two channels in the
conclusion act on the original tensor powers alone. -/
theorem pulse_physical_equivalence
    (hp : ∀ j, IsFaithfulState (P j)) (hq : ∀ j, IsFaithfulState (Q j))
    {S : J → Space b} (hs : ∀ j, IsQuantumState (S j)) (ho : pulseOverlap S)
    (K : CPTPMap (Word d n × Fin b) (Word e m × Fin b))
    (hk : ∀ j, K.apply (tensorPowerMat (P j) n ⊗ₖ S j) = tensorPowerMat (Q j) m ⊗ₖ S j) :
    (m:ℝ) * pulseReading f Q ≤ (n:ℝ) * pulseReading f P ∧
    ((n:ℝ) * pulseReading f P = (m:ℝ) * pulseReading f Q ↔ pulseReversible P Q n m) := by
  obtain ⟨r,hr,A,ha,Φ,hΦ⟩ := pulse_positive_return
    (P := fun j => tensorPowerMat (P j) n) (Q := fun j => tensorPowerMat (Q j) m)
    (fun j => tensorPowerMat_isFaithfulState (hp j) n)
    (fun j => tensorPowerMat_isFaithfulState (hq j) m) hs ho K hk
  let _ : NeZero r := ⟨hr.ne'⟩
  have p := pulse_tensor_profile n (pulse_physical_profile f P (fun j => (hp j).1))
  have q := pulse_tensor_profile m (pulse_physical_profile f Q (fun j => (hq j).1))
  have c := pulse_physical_profile f A ha
  have h := pulse_equivalence (K := Φ) (S := A) pulse_domain_connected
    pulse_domain_axis pulse_domain_contains (pulse_schedule_from_envelope f)
    p q c.factor (fun z hz => by
      rw [c.edge z hz]
      exact pulse_has_mean (ha _) (ha _) _) hΦ
  rw [pulse_tensor_rate n (pulse_generator_hermitian f P),
    pulse_tensor_rate m (pulse_generator_hermitian f Q)] at h
  exact h

theorem pulse_unassisted_equivalence
    (hp : ∀ j, IsFaithfulState (P j)) (hq : ∀ j, IsFaithfulState (Q j))
    (K : CPTPMap (Word d n) (Word e m))
    (hk : ∀ j, K.apply (tensorPowerMat (P j) n) = tensorPowerMat (Q j) m) :
    (m:ℝ) * pulseReading f Q ≤ (n:ℝ) * pulseReading f P ∧
    ((n:ℝ) * pulseReading f P = (m:ℝ) * pulseReading f Q ↔ pulseReversible P Q n m) := by
  have p := pulse_tensor_profile n (pulse_physical_profile f P (fun j => (hp j).1))
  have q := pulse_tensor_profile m (pulse_physical_profile f Q (fun j => (hq j).1))
  have h := pulse_profile_order (K := pulseOne K) pulse_domain_connected
    pulse_domain_axis pulse_domain_contains (pulse_schedule_from_envelope f) p q
    pulse_factor_const (fun z hz => by
      rw [p.edge z hz,q.edge z hz,conjTranspose_one,Matrix.one_mul]
      exact pulse_one_le K (pulse_mean_data K (p.pos _) (p.pos _) (q.pos _) (q.pos _)
        (hk _) (hk _) ((pulse_schedule_from_envelope f).range z hz)))
  unfold pulseReading
  rw [← pulse_tensor_rate n (pulse_generator_hermitian f P),
    ← pulse_tensor_rate m (pulse_generator_hermitian f Q)]
  refine ⟨h.1,fun he => h.2 he.le,?_⟩
  rintro ⟨_,Ψ,hΨ⟩
  exact le_antisymm (pulse_profile_single pulse_domain_connected pulse_domain_axis
    pulse_domain_contains (pulse_schedule_from_envelope f) q p Ψ (fun j => (hΨ j).2)) h.1

end QuantumCommon
