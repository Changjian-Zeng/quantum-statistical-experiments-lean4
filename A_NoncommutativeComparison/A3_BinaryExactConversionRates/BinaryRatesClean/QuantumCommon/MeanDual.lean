import QuantumCommon.OrderShortBeta

/-! Common substates are transposed by the same involution at every
block length. The resulting identities use only definitions and do not
assert attainment or boundedness outside the usual parameter interval. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I]

theorem mean_dual_traces (A B : Sq I) :
    commonTraces Aᵀ Bᵀ = commonTraces A B := by
  ext r
  constructor
  · rintro ⟨W,hw,ha,hb,hr⟩
    refine ⟨Wᵀ,hw.transpose,?_,?_,by rwa [trace_transpose]⟩
    · simpa only [transpose_sub,transpose_transpose] using ha.transpose
    · simpa only [transpose_sub,transpose_transpose] using hb.transpose
  · rintro ⟨W,hw,ha,hb,hr⟩
    refine ⟨Wᵀ,hw.transpose,?_,?_,by rwa [trace_transpose]⟩
    · simpa only [transpose_sub] using ha.transpose
    · simpa only [transpose_sub] using hb.transpose

omit [Fintype I] in
theorem mean_dual_power (A : Sq I) (n : ℕ) : tpow Aᵀ n = (tpow A n)ᵀ := by
  induction n with
  | zero =>
    change (1 : Sq Unit) = (1 : Sq Unit)ᵀ
    rw [transpose_one]
  | succ n ih =>
    rw [tpow_succ,tpow_succ,ih]
    rfl

theorem mean_dual_scaled (A B : Sq I) (n : ℕ) (x y : ℂ) :
    commonTraces (x • tpow Aᵀ n) (y • tpow Bᵀ n) =
    commonTraces (x • tpow A n) (y • tpow B n) := by
  rw [mean_dual_power,mean_dual_power]
  exact mean_dual_traces (x • tpow A n) (y • tpow B n)

theorem mean_dual_mass (A B : Sq I) (n : ℕ) :
    maximalMass Aᵀ Bᵀ n = maximalMass A B n := by
  rw [maximalMass,maximalMass,mean_dual_power,mean_dual_power,mean_dual_traces]

theorem mean_dual_root (A B : Sq I) :
    commonRoot Aᵀ Bᵀ = commonRoot A B := by
  unfold commonRoot
  simp only [mean_dual_mass]

theorem mean_dual_profile (A B : Sq I) (s : ℝ) :
    commonProfile Aᵀ Bᵀ s = commonProfile A B s := by
  have h (t : ℝ) : commonRoot Aᵀ (tiltRow Bᵀ t) = commonRoot A (tiltRow B t) :=
    mean_dual_root A (tiltRow B t)
  simp only [commonProfile,tiltValues,h]

theorem mean_dual_scales (A B : Sq I) :
    shortScales Aᵀ Bᵀ = shortScales A B := by
  unfold shortScales
  rw [mean_dual_profile]
  ext y
  constructor
  · rintro ⟨hx,hy,W,hw,ha,hb⟩
    refine ⟨hx,hy,Wᵀ,⟨hw.1.transpose,by rw [trace_transpose,hw.2]⟩,?_,?_⟩
    · simpa only [transpose_sub,transpose_transpose,transpose_smul] using ha.transpose
    · simpa only [transpose_sub,transpose_transpose,transpose_smul] using hb.transpose
  · rintro ⟨hx,hy,W,hw,ha,hb⟩
    refine ⟨hx,hy,Wᵀ,⟨hw.1.transpose,by rw [trace_transpose,hw.2]⟩,?_,?_⟩
    · simpa only [transpose_sub,transpose_smul] using ha.transpose
    · simpa only [transpose_sub,transpose_smul] using hb.transpose

theorem mean_dual_beta (A B : Sq I) :
    shortBeta Aᵀ Bᵀ = shortBeta A B := by
  rw [shortBeta,shortBeta,mean_dual_scales]

end QuantumCommon
