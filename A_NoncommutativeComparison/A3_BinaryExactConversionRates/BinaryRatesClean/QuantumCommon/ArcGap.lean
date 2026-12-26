import QuantumCommon.ArcProportion

/-! A strict circle certificate implies a uniform fractional loss.
Neither an attained rate nor closure under addition of *different*
auxiliary policies is assumed. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : τ → Sq ι} {Y : τ → Sq κ}
    {L : Sq ι} {U : Sq κ} {P : ι → ι → Polynomial ℂ} {Q : κ → κ → Polynomial ℂ}

theorem arcGap_strict (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (he : U.trace.re < L.trace.re) :
    ∃ k : ℕ, 0 < k ∧ ∀ n m, indexCovered X Y n m → n + k*m ≤ k*n := by
  have st := Consumer.stableCovered (X:=X) (Y:=Y) (fun i => (hx i).2) (fun i => (hy i).2)
  have hno : ∀ i : ℕ, 0 < i → ¬ indexCovered X Y i i := by
    intro i hi hi'
    exact (pow_lt_pow_left₀ he (Complex.nonneg_iff.mp h.2.1.trace_nonneg).1 hi.ne').not_ge
      (indexCircle_block hx hy h hi')
  have ub : (1:ℝ) ∈ upperBounds (blockSlopes (indexCovered X Y)) := by
    rintro _ ⟨n,m,hn,hm,rfl⟩
    obtain ⟨_,s,w,p⟩ := st.2 n m hm
    have e := lt_of_not_ge fun g => hno n hn (p n n (s.down w g))
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),one_mul]
    exact_mod_cast e.le
  have z : ¬ IsLUB (eventualRates (indexCovered X Y)) 1 :=
    fun a => he.not_ge (Consumer.circleUnit hx hy h (fun _ _ y => y) a)
  unfold IsLUB at z
  rw [← covered_upper st] at z
  have z' : ¬ ∀ c ∈ upperBounds (blockSlopes (indexCovered X Y)), 1 ≤ c :=
    fun g => z ⟨ub,g⟩
  push Not at z'
  obtain ⟨c,hc,hlt⟩ := z'
  have hp := sub_pos.mpr hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (1-c))
  have hk' := (div_lt_iff₀ hp).mp hk
  have kp := lt_trans (div_pos zero_lt_one hp) hk
  refine ⟨k,by exact_mod_cast kp,?_⟩
  intro n m e
  by_cases hn : n = 0
  · subst n
    obtain ⟨_,s,w,p⟩ := st.2 0 m e
    by_cases hm : m = 0
    · simp [hm]
    · exact (hno m (Nat.pos_of_ne_zero hm) (p m m (by simpa using s.add (s.empty m) w))).elim
  have hnm : (m:ℝ) ≤ c*n :=
    (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n)).mp
      (hc ⟨n,m,Nat.pos_of_ne_zero hn,e,rfl⟩)
  have f := mul_le_mul_of_nonneg_left hnm kp.le
  have g := mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α := ℝ) n)
  have a : (n:ℝ) + k*(m:ℝ) ≤ k*(n:ℝ) := by linarith only [f,g]
  exact_mod_cast a

theorem arcTurn_gap {V : Fin 3 → Sq ι} (hv : ∀ i, State (V i)) (hne : arcTurn V ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ n m, indexCovered V (fun i => (V i)ᵀ) n m → n + k*m ≤ k*n := by
  have hx := indexState_quantum hv
  have hy := arcTurn_transpose_state hv
  rcases arcTurn_strict hv hne with ⟨_,_,_,_,h,e⟩|⟨_,_,_,_,h,e⟩
  · exact arcGap_strict hx hy h e
  · obtain ⟨k,hk,p⟩ := arcGap_strict hy hx h e
    exact ⟨k,hk,fun n m w => p n m (Consumer.mirrorCovered w)⟩

theorem arcTurn_rows_gap (e : Fin 3 → τ) (hv : ∀ i, State (X (e i)))
    (hne : arcTurn (fun i => X (e i)) ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ n m, indexCovered X (fun i => (X i)ᵀ) n m → n + k*m ≤ k*n := by
  obtain ⟨k,hk,p⟩ := arcTurn_gap (V := fun i => X (e i)) hv hne
  exact ⟨k,hk,fun n m w => p n m (indexCovered_subfamily e w)⟩

end QuantumCommon
