import SpectralReturn.Obstruction

noncomputable section
namespace SpectralReturn
open Real Matrix QuantumCommon FlagCriteria.Radius BlockDiagMemory QuantumFlags Filter Topology

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {d : ℕ} {a A : ℝ}

def commutingCuts (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ)
    (d : ℕ) (A : ℝ) : Prop :=
  ∀ b : ℝ, b < A/2 → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ K : Register k,
    available X Y d n K → Commute (K 0) (K 1) → b*√(n:ℝ) ≤ information K

def classicalCuts (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ)
    (d : ℕ) (A : ℝ) : Prop :=
  ∀ b : ℝ, b < A/2 → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ w : Fin 2 → Fin k → ℝ,
    positiveRows w → fixedBlocks X Y (classicalRegister w) n (n-d) →
      b*√(n:ℝ) ≤ -log (∑ j, √(w 0 j * w 1 j))

theorem commutingCuts.classical (h : commutingCuts X Y d A) : classicalCuts X Y d A := by
  intro b hb
  filter_upwards [h b hb] with n hn
  intro k w hw ht
  rw [← classical_information hw]
  apply hn k _ ⟨classical_pair hw,ht⟩
  show classicalRegister w 0 * classicalRegister w 1 =
    classicalRegister w 1 * classicalRegister w 0
  simp only [classicalRegister, labelState, diagonal_mul_diagonal, mul_comm]

theorem exp_cut {b c : ℝ} (hc : 0 < c) (hb : b < a) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ c * exp (-(a*√(n:ℝ))) →
      b*√(n:ℝ) ≤ -log x := by
  have top : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (eventually_ge_atTop (log c / (a-b)))] with n hn
  intro x hx he
  have hr := log_le_log hx he
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at hr
  have hh := (div_le_iff₀ (sub_pos.mpr hb)).mp hn
  linarith

theorem barrier.cuts (h : barrier X Y d a) : lowerCuts X Y d (a/2) := by
  obtain ⟨p,hp,ev⟩ := h
  intro b hb
  filter_upwards [ev,exp_cut (show 0 < √(2/p) by positivity)
    (show b < a/4 by linarith)] with n e t
  intro k K hk
  apply t _ (fidelity_range hk.1).1
  rw [show a/4 * √(n:ℝ) = a * √(n:ℝ) / 4 by ring]
  exact (e k K hk).2.2.1

theorem barrier.commuting_cuts (h : barrier X Y d a) : commutingCuts X Y d a := by
  obtain ⟨p,hp,ev⟩ := h
  intro b hb
  filter_upwards [ev,exp_cut (show 0 < 2/p by positivity) hb] with n e t
  intro k K hk hc
  apply t _ (fidelity_range hk.1).1
  rw [show a/2 * √(n:ℝ) = a * √(n:ℝ) / 2 by ring]
  exact (e k K hk).2.2.2 hc

theorem barrier.classical_cuts (h : barrier X Y d a) : classicalCuts X Y d a :=
  h.commuting_cuts.classical

theorem cuts (ha : 0 < A) (h : ∀ a : ℝ, 0 < a → a < A → barrier X Y d a) :
    lowerCuts X Y d (A/2) := by
  intro b hb
  obtain ⟨a,hl,hu⟩ := exists_between (max_lt ha (show 4*b < A by linarith))
  obtain ⟨h₀,hb'⟩ := max_lt_iff.mp hl
  exact (h a h₀ hu).cuts b (by linarith)

theorem commuting_cuts (ha : 0 < A) (h : ∀ a : ℝ, 0 < a → a < A → barrier X Y d a) :
    commutingCuts X Y d A := by
  intro b hb
  obtain ⟨a,hl,hu⟩ := exists_between (max_lt ha (show 2*b < A by linarith))
  obtain ⟨h₀,hb'⟩ := max_lt_iff.mp hl
  exact (h a h₀ hu).commuting_cuts b (by linarith)

theorem classical_cuts (ha : 0 < A) (h : ∀ a : ℝ, 0 < a → a < A → barrier X Y d a) :
    classicalCuts X Y d A :=
  (commuting_cuts ha h).classical

end SpectralReturn
