import WeightTransfer

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d : ℕ} {X : I → Mat (Fin d)}
  {C r : ℝ}

def SimulationBounds (hx : ∀ i, IsQuantumState (X i)) (n : ℕ) (ε : ℝ) : Prop :=
  shift (error (copies X n)) (aggregate (copies X n)) ε ∧
  shift (aggregate (copies X n)) (error (copies X n)) ε ∧
  (∃ M : Test I (Fin n → Fin d), ∀ i, error (copies X n) M i ≤ pairPeak (copies X n) + ε) ∧
  ∀ (k : ℕ), 1 ≤ k → ∀ (B : Type) [Fintype B] [DecidableEq B]
    (Y : I → Mat B) (hy : ∀ i, IsQuantumState (Y i)),
    let p := pairPeak (copies X n)
    let s := sim (fun i => input_copies n i hx) hy k
    (∃ P, ∀ i, s P i ≤ p + ε) ∧
    (∀ P, p - optimum worst (error Y) - ε ≤ worst (s P)) ∧
    p - optimum worst (error Y) - ε ≤ optimum worst s ∧ optimum worst s ≤ p + ε

theorem uniform_simulation [Nonempty I] (hx : ∀ i, IsQuantumState (X i))
    {n : ℕ} {ε : ℝ} (hu : additive (copies X n) ε) : SimulationBounds hx n ε := by
  have hz := fun i => input_copies n i hx
  obtain ⟨l,r⟩ := (additive_iff hz).mp hu
  exact ⟨l,r,bounded_measurement hz hu,fun _ hk _ _ _ _ hy => one_channel hz hy hu hk⟩

theorem mixed_simulation (hf : ∀ i, IsFaithfulState (X i))
    (_hd : Function.Injective X) (h : leastQuantum hf C) (_hr : 0 < r)
    (hu : ∀ᶠ n : ℕ in atTop, additive (copies X n) (exp (-(C+r)*n))) :
    ∀ᶠ n : ℕ in atTop, SimulationBounds (fun i => (hf i).isQuantumState) n
      (exp (-(C+r)*n)) := by
  obtain ⟨i,_⟩ := h.2
  let _ : Nonempty I := ⟨i⟩
  exact hu.mono fun _ u => uniform_simulation _ u

theorem mixed_relative (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (h : leastQuantum hf C) (hr : 0 < r)
    (hu : ∀ᶠ n : ℕ in atTop, additive (copies X n) (exp (-(C+r)*n))) :
    ∀ w : ℕ → I → ℝ, slow w →
      ∀ᶠ n : ℕ in atTop, |optimum (weighted (w n)) (error (copies X n)) -
        pairSum (copies X n) (w n)| ≤ exp (-(r/4)*n) * pairSum (copies X n) (w n) := by
  obtain ⟨i,_⟩ := h.2
  let _ : Nonempty I := ⟨i⟩
  intro w hw
  have p : 0 < r/4 := by positivity
  have lower (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, ∀ i, exp (-a*n) ≤ w n i :=
    (slow_bounds hw ha).mono fun _ t i => (t i).1
  obtain ⟨e,b⟩ := varying_pair_lower hf hd h p lower
  filter_upwards [hu,b,total_weight_bound hw p,
    absorb_two_terms (C := C) hr (Fintype.card I)] with n u l t a
  have s := l.trans (edge_below_sum hf e (fun i => (hw.1 n i).le) n)
  have up := remove_normalization (copies X n) (a := 0) (b := exp (-(C+r)*n))
    (fun v hv => by rw [zero_mul,zero_add]; exact u v hv) (hw.1 n)
  rw [zero_mul,zero_add] at up
  exact up.trans ((le_add_of_nonneg_left
    (mul_nonneg (exp_pos _).le ((exp_pos _).le.trans s))).trans (a _ _ s t))

theorem mixed_fixed (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (h : leastQuantum hf C) (hr : 0 < r)
    (hu : ∀ᶠ n : ℕ in atTop, additive (copies X n) (exp (-(C+r)*n))) :
    ∀ w : I → ℝ, (∀ i, 0 < w i) →
      ∀ᶠ n : ℕ in atTop, |optimum (weighted w) (error (copies X n)) -
        pairSum (copies X n) w| ≤ exp (-(r/4)*n) * pairSum (copies X n) w :=
  fun w hw => mixed_relative hf hd h hr hu (fun _ => w) (fixed_slow hw)

end MultipleDecisions
