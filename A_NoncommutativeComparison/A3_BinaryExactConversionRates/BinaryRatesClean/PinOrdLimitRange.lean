import PinOrdLimitSelect

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open CongruentForms BlockDiagMemory
open scoped Kronecker
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem phase_unit {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

theorem phase_isometry {v : D → ℂ} (h : ∀ i, ‖v i‖ = 1) :
    Matrix.diagonal v ∈ unitary (Sq D) := by
  constructor
  · change (Matrix.diagonal v)ᴴ * Matrix.diagonal v = 1
    rw [Matrix.diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    exact funext fun i => (mul_comm _ _).trans (phase_unit (h i))
  · change Matrix.diagonal v * (Matrix.diagonal v)ᴴ = 1
    rw [Matrix.diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    exact funext fun i => phase_unit (h i)

def phase (l : D) {z : ℂ} (hz : ‖z‖ = 1) : Rot D :=
  ⟨Matrix.diagonal (fun i => if i = l then z else 1),
    phase_isometry fun i => by split <;> simp [hz]⟩

theorem word_phase (n : ℕ) (l : D) {z : ℂ} (hz : ‖z‖ = 1) :
    wordRep n (phase l hz) = Matrix.diagonal (fun i => z ^ wordType i l) := by
  ext i j : 1
  rw [wordRep,tensorPowerMat_apply,phase]
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq,wordType,← Finset.prod_filter,Finset.prod_const]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (diagonal_apply_ne _ hk)

theorem pair_phase (n : ℕ) (l : D) {z : ℂ} (hz : ‖z‖ = 1) :
    pairRep n (phase l hz) = Matrix.diagonal (fun i =>
      (z ^ wordType i.1 l) * conj (z ^ wordType i.2 l)) := by
  rw [pairRep,word_phase,Matrix.diagonal_map (map_zero (starRingEnd ℂ)),diagonal_kronecker_diagonal]

theorem label_count (a : Fin n → D) (l : D) : wordType a l ≤ n := by
  simpa [wordType] using Finset.card_filter_le Finset.univ (fun i => a i = l)

theorem word_filter (n : ℕ) (l : D) (P : ℕ → Prop) [DecidablePred P] :
    Matrix.diagonal (fun i => if P (wordType i l) then (1:ℂ) else 0) ∈
      Submodule.span ℂ (Set.range (wordRep (D:=D) n)) := by
  have h := Complex.isPrimitiveRoot_exp (n+1) (by omega)
  have hz := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by omega)
  refine diagonal_select (word_one n) (word_mul n) (phase l hz) (word_phase n l hz)
    (fun i => P (wordType i l)) ?_
  intro i j t
  rw [h.pow_inj (Nat.lt_succ_of_le (label_count i l)) (Nat.lt_succ_of_le (label_count j l)) t]
  exact id

theorem pair_difference {a b c d : ℕ} {z : ℂ} (h : IsPrimitiveRoot z (2*n+1))
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (t : z^a * conj (z^b) = z^c * conj (z^d)) :
    (a:ℤ) - b = (c:ℤ) - d := by
  have hz := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by omega)
  have m (i : ℕ) : z^i * conj (z^i) = 1 := phase_unit (by rw [norm_pow,hz,one_pow])
  have e : z^(a+d) = z^(c+b) := by
    rw [pow_add,pow_add]
    calc
      _ = z^a * conj (z^b) * (z^b * z^d) := by
        rw [← mul_assoc,mul_assoc (z^a),mul_comm _ (z^b),m,mul_one]
      _ = z^c * z^b := by
        rw [t,mul_comm (z^b),← mul_assoc,mul_assoc (z^c),mul_comm _ (z^d),m,mul_one]
  have E := h.pow_inj (by omega) (by omega) e
  omega

theorem pair_filter (n : ℕ) (l : D) (P : ℤ → Prop) [DecidablePred P] :
    Matrix.diagonal (fun i => if P ((wordType i.1 l:ℤ) - wordType i.2 l) then (1:ℂ) else 0) ∈
      Submodule.span ℂ (Set.range (pairRep (D:=D) n)) := by
  have h := Complex.isPrimitiveRoot_exp (2*n+1) (by omega)
  have hz := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by omega)
  refine diagonal_select (pair_one n) (pair_mul n) (phase l hz) (pair_phase n l hz)
    (fun i => P ((wordType i.1 l:ℤ) - wordType i.2 l)) ?_
  intro i j t
  rw [pair_difference h (label_count i.1 l) (label_count i.2 l)
    (label_count j.1 l) (label_count j.2 l) t]
  exact id

end PinOrd
#print axioms PinOrd.phase_unit
#print axioms PinOrd.phase_isometry
#print axioms PinOrd.phase
#print axioms PinOrd.word_phase
#print axioms PinOrd.pair_phase
#print axioms PinOrd.label_count
#print axioms PinOrd.word_filter
#print axioms PinOrd.pair_difference
#print axioms PinOrd.pair_filter
