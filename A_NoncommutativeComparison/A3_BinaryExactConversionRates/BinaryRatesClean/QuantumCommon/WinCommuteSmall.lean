import QuantumCommon.WinCommute
import QuantumCommon.WinDimension

/-! Up to dimension two, allowing a mixed auxiliary anchor gives
    exactly the same possibilities as requiring a pure one. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {d : ℕ}

theorem winCommuteSmall_values (hd : d ≤ 2) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : ∑ i, x i = 1) :
    (∀ i, 0 < x i) ∨ ∀ i, x i * x i = x i := by
  by_cases h : ∀ i, 0 < x i
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := le_antisymm hi (hx i)
  interval_cases d
  · exact Fin.elim0 i
  · simp only [Fin.sum_univ_one] at ht
    fin_cases i
    simp at he
    linarith
  · rw [Fin.sum_univ_two] at ht
    fin_cases i
    · change x 0 = 0 at he
      have h1 : x 1 = 1 := by linarith
      intro j
      fin_cases j <;> simp [he,h1]
    · change x 1 = 0 at he
      have h0 : x 0 = 1 := by linarith
      intro j
      fin_cases j <;> simp [he,h0]

theorem winCommuteSmall_cases (hd : d ≤ 2) {S : Sq (Fin d)} (hs : IsQuantumState S) :
    S.PosDef ∨ S*S = S := by
  let E : Sq (Fin d) := hs.1.1.eigenvectorUnitary
  let x := hs.1.1.eigenvalues
  have ht : ∑ i, x i = 1 := by
    have h := congrArg Complex.re hs.2
    rw [hs.1.1.trace_eq_sum_eigenvalues, Complex.re_sum] at h
    exact h
  have he : S = E * realDiag x * Eᴴ := spec_eq hs.1.1
  rcases winCommuteSmall_values hd x hs.1.eigenvalues_nonneg ht with hp | hi
  · have hu : IsUnit E := Unitary.isUnit_coe (U := hs.1.1.eigenvectorUnitary)
    left
    rw [he]
    exact hu.posDef_star_right_conjugate_iff.mpr (realDiag_pos hp)
  · have hu : Eᴴ * E = 1 := Unitary.coe_star_mul_self hs.1.1.eigenvectorUnitary
    have hh : realDiag x * realDiag x = realDiag x := by
      rw [realDiag, diagonal_mul_diagonal]
      simp only [← Complex.ofReal_mul, hi]
    right
    rw [he, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Eᴴ,
      hu, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E, hh]

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}

theorem winCommuteSmall_direct (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (hd : 0 < d)
    (h : Exact ![A,J*Jᴴ] ![B,L*Lᴴ]) : WinTable A J B L d := by
  refine ⟨hd, fun _ => 1, fun _ => 1, fun _ => zero_lt_one, fun _ => zero_lt_one, ?_⟩
  intro v hv
  refine Finset.sum_le_sum fun _ _ => ?_
  rw [mul_one, one_mul, one_mul]
  exact (winRead_exact_iff ha hb hj hl).mp h v hv

theorem winCommuteSmall_iff (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (hd : d ≤ 2) :
    WinReturn A J B L false d ↔ WinReturn A J B L true d := by
  refine ⟨?_, winReturn_forget⟩
  rintro ⟨D,S,hD,hS,hp,_,he⟩
  rcases winCommuteSmall_cases hd hS with hpos | hpure
  · have hn : 0 < d := by
      by_contra! h
      have hd0 : d = 0 := by omega
      subst d
      simp [Matrix.trace] at hp
    have hz : IsQuantumState (J*Jᴴ) := by
      refine ⟨posSemidef_self_mul_conjTranspose J, ?_⟩
      rw [trace_mul_comm, hj]
      simp
    have h := winCommute_faithful ha hz hb hl hD hS hpos he
    exact winTable_realize ha hb hj hl (winCommuteSmall_direct ha hb hj hl hn h)
  · exact ⟨D,S,hD,hS,hp,fun _ => hpure,he⟩

theorem winCommuteSmall_minimum (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (hd : d ≤ 2)
    (h : WinReturn A J B L false d) :
    ∃ k, k ≤ d ∧ IsLeast {i | WinReturn A J B L false i} k ∧
      IsLeast {i | WinReturn A J B L true i} k ∧ IsLeast {i | WinTable A J B L i} k := by
  obtain ⟨k,m,hk,hm,ht,hkm,_⟩ := winReturn_minimum ha hb hj hl ⟨d,h⟩
  have hkd : k ≤ d := hk.2 h
  have hmk : m ≤ k := hm.2 ((winCommuteSmall_iff ha hb hj hl (hkd.trans hd)).mp hk.1)
  obtain rfl := le_antisymm hkm hmk
  exact ⟨k,hkd,hk,hm,ht⟩

end QuantumCommon
