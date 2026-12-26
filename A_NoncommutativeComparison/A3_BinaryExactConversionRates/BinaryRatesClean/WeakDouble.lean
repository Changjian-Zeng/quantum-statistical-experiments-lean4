import PhaseRateCone
import SupportRateAll
import QuantumCommon.BinOne
import QuantumCommon.JdOrder

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G}

theorem weak_attach (hs : IsQuantumState σ) (X : Fin 2 → Sq G) :
    Exact X (fun i => X i ⊗ₖ σ) := by
  obtain ⟨T,t⟩ := constant_state_channel Unit σ hs
  have k : Exact (fun _ : Fin 2 => (1 : Sq Unit)) (fun _ => σ) :=
    ⟨T,fun _ => by rw [t]; simp⟩
  exact exact_trans (binOne_attach X) (exact_kron (exact_id X) k)

theorem weak_cross (hs : IsQuantumState σ) (ρ : Sq G) :
    Emits (binaryRows ρ σ) 1 (σ ⊗ₖ σ) (ρ ⊗ₖ σ) ∧
    Emits (binaryRows ρ σ) 1 (σ ⊗ₖ σ) (σ ⊗ₖ ρ) := by
  have e := weak_attach hs (binaryRows ρ σ)
  have f := exact_trans e (jdSwap (Z := binaryRows ρ σ) (Y := fun _ => σ))
  constructor
  · obtain ⟨T,t⟩ := e
    exact emit_one ⟨T,by intro i; fin_cases i; exact t 0; exact t 1⟩
  · obtain ⟨T,t⟩ := f
    exact emit_one ⟨T,by intro i; fin_cases i; exact t 0; exact t 1⟩

theorem weak_double_small (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (ne : ρ ≠ σ) {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ c ∈ Set.Icc (0:ℝ) a,
    Emits (binaryRows ρ σ) 1 (σ ⊗ₖ σ) (c • (ρ ⊗ₖ ρ) + (t^2) • (σ ⊗ₖ σ)) := by
  obtain ⟨b,hb,_,g⟩ := gain_all hr hs ne
  refine ⟨b*t^2,by positivity,?_⟩
  intro c hc
  rcases hc.1.eq_or_lt with h|h
  · subst c
    rw [zero_smul,zero_add]
    have s : IsQuantumState (σ ⊗ₖ σ) :=
      ⟨hs.1.kronecker hs.1,by rw [trace_kronecker,hs.2,one_mul]⟩
    obtain ⟨T,q⟩ := constant_state_channel G _ s
    apply emit_scale _ (by positivity)
    apply emit_one
    refine ⟨T,?_⟩
    intro i
    fin_cases i
    · change T.apply ρ = _
      rw [q,hr.2,one_smul]
      rfl
    · change T.apply σ = _
      rw [q,hs.2,one_smul]
      rfl
  · have p : 0 < c+t^2 := by positivity
    have l : c/(c+t^2) ≤ b :=
      (div_le_iff₀ p).mpr (hc.2.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.le) hb.le))
    have w := emit_scale (emit_one (g _ ⟨div_pos h p,l⟩)) p
    rwa [smul_add,smul_smul,smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ p.ne',
      add_sub_cancel_left] at w

theorem double_base (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ)
    {t : ℝ} (ht : 0<t) :
    ∃ a : ℝ, 0 < a ∧ ∀ c ∈ Set.Icc (0:ℝ) a,
      Emits (binaryRows ρ σ) 1 (σ ⊗ₖ σ)
        (((ρ + t • σ) ⊗ₖ (ρ + t • σ)) - (1 - c) • (ρ ⊗ₖ ρ)) := by
  obtain ⟨a,ha,h⟩ := weak_double_small hr hs ne ht
  obtain ⟨l,r⟩ := weak_cross hs ρ
  refine ⟨a,ha,fun c hc => ?_⟩
  have b := emit_add (h c hc) (emit_add (emit_scale l ht) (emit_scale r ht))
  convert b using 1
  rw [add_kronecker,kronecker_add,kronecker_add,kronecker_smul,smul_kronecker,
    smul_kronecker,kronecker_smul,smul_smul,sq,sub_smul,one_smul]
  abel

end ArcRates
#print axioms ArcRates.weak_attach
#print axioms ArcRates.weak_cross
#print axioms ArcRates.weak_double_small
#print axioms ArcRates.double_base
