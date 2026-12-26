import WordAlgebra
import SplitColumns
import MassSpectrum
import TensorLower

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3000000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

/-- The central eigenvalue multiplying a compressed eigenvalue is bounded by the
    dimension of the entire algebra. The ambient tensor may be singular. -/
theorem word_eigen (Z : Fin 2 → Sq I) (n : ℕ) (i : Fin 2)
    {U : Type} [Fintype U] {v : U → ℝ} {E : U → Sq (PairClass I n)}
    (h : AtSpectrum (compressed Z n i) v E) (k : U) :
    ∃ (m : ℝ) (C : Matrix (Fin n → I) (PairClass I n) ℂ),
      0 < m ∧ m ≤ Fintype.card (PairClass I n) ∧ C ≠ 0 ∧
      tensorPowerMat (Z i) n * C = ((m*v k:ℝ):ℂ) • C := by
  have hp := center_pos (word_one I n)
  obtain ⟨J,fj,m,S,s⟩ := atAngle_spectrum hp.posSemidef
  have ht := mass_commute hp s (word_comm (arcOrbit_tensor (Z i) n))
  obtain ⟨j,C,nz,e⟩ := splitCol_eigen s (mass_complete hp s)
    (basis_gram (word_ortho I n)) ht (word_intertwine Z n i) (h.ne k) (h.eig k)
  refine ⟨m j,C,s.pos j,?_,nz,e⟩
  have b := mass_trace_bound s j
  rwa [center_trace (word_ortho I n), Complex.natCast_re] at b

def SpectralFloor (X : Sq I) (c : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (v : U → ℝ) (E : U → Sq I), AtSpectrum X v E →
    ∀ k, v k ∈ Set.Icc (exp (-c)) 1

theorem word_bound_exact (hz : ∀ i, IsQuantumState (Z i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n i, SpectralFloor (compressed Z n i)
      (n*L + log (Fintype.card (PairClass I n))) := by
  obtain ⟨L,hl,low⟩ := tensor_pair_floor hz
  refine ⟨L,hl,?_⟩
  intro n i U _ v E h k
  refine ⟨?_,state_cap ((word_exact Z n).2.2 hz i) h k⟩
  obtain ⟨m,C,mp,mu,nz,e⟩ := word_eigen Z n i h k
  have b := low i n _ C (m*v k) nz (mul_pos mp (h.pos k)) e
  have p := mp.trans_le mu
  rw [neg_add,exp_add,exp_neg (log _),exp_log p,← div_eq_mul_inv]
  exact (div_le_iff₀ p).mpr (b.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left mu (h.pos k).le))

theorem word_card_pos (hz : ∀ i, IsQuantumState (Z i)) (n : ℕ) :
    0 < Fintype.card (PairClass I n) := by
  apply Fintype.card_pos_iff.mpr
  by_contra h
  have : IsEmpty (PairClass I n) := not_nonempty_iff.mp h
  have u := ((word_exact Z n).2.2 hz 0).2
  simp [Matrix.trace] at u

theorem word_log_dim (hz : ∀ i, IsQuantumState (Z i)) (n : ℕ) :
    log (Fintype.card (PairClass I n)) ≤ (n:ℝ) * (Fintype.card I ^ 2 : ℕ) := by
  have a : (Fintype.card (PairClass I n) : ℝ) ≤ ((n:ℝ)+1)^(Fintype.card I^2) := by
    exact_mod_cast card_pairClass I n
  have b := log_le_log (Nat.cast_pos.mpr (word_card_pos hz n)) a
  rw [log_pow] at b
  have k := log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
  rw [add_sub_cancel_right] at k
  rw [mul_comm]
  exact b.trans (mul_le_mul_of_nonneg_left k (by positivity))

theorem word_bound (hz : ∀ i, IsQuantumState (Z i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n i, SpectralFloor (compressed Z n i) (n*B) := by
  obtain ⟨L,hl,h⟩ := word_bound_exact hz
  refine ⟨L + (Fintype.card I ^ 2 : ℕ),by positivity,?_⟩
  intro n i U _ v E s k
  obtain ⟨a,b⟩ := h n i U v E s k
  refine ⟨le_trans (exp_le_exp.mpr (neg_le_neg ?_)) a,b⟩
  rw [mul_add]
  exact add_le_add_right (word_log_dim hz n) _

end WordFixed
#print axioms WordFixed.word_eigen
#print axioms WordFixed.SpectralFloor
#print axioms WordFixed.word_bound_exact
#print axioms WordFixed.word_card_pos
#print axioms WordFixed.word_log_dim
#print axioms WordFixed.word_bound
