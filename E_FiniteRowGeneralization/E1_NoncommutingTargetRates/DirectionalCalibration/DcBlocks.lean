import DcLinear
import DcInitial

namespace DirectionalCalibration
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I}

omit [DecidableEq I] in
theorem law_state {p : T → (Unit ⊕ T) → ℝ} (hp : BasisLaw X p) (i : T) :
    IsQuantumState (diagLaw (p i)) := by
  constructor
  · apply posSemidef_diagonal_iff.mpr
    intro a
    exact_mod_cast hp.1 i a
  · rw [diagLaw,trace_diagonal,← Complex.ofReal_sum,hp.2.1,Complex.ofReal_one]

theorem local_batches (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    {m : T → (Unit ⊕ T) → ℝ} (hm : BasisLaw X m) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ b : ℕ, 0 < b ∧ ∀ (V Y : T → Sq J) (δ : ℝ), 0 ≤ δ → δ ≤ r/2 →
      (∀ u : ℝ, 0 < u → u < r →
        Exact (fun i => diagLaw (Blend m u i) ⊗ₖ V i)
          (fun i => diagLaw (Blend m (u+δ) i) ⊗ₖ Y i)) →
      ∀ k : ℕ, ∃ a : ℕ, (a : ℝ) ≤ (b : ℝ)*(2/(r/2)+1)*((k : ℝ)*δ+1) ∧
        Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k)
          (fun i => tensorPowerMat (Y i) k) := by
  have h0 : r/4 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨b,hb,hb'⟩ := law_prepared hx hi (blend_law hm h0)
  refine ⟨b,hb,fun V Y δ hd hs h k => linear_batches X V Y b (r/2)
    (by linarith) δ hd hs ?_ k⟩
  intro l hl
  let u (j : ℕ) := r/4 + j*δ
  let E (j : ℕ) (i : T) := diagLaw (Blend m (u j) i)
  have hu : ∀ j ≤ l, 0 < u j ∧ u j < r := by
    intro j hj
    have h' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd).trans hl
    unfold u
    exact ⟨by positivity,by linarith⟩
  have he : ∀ i, IsQuantumState (E l i) :=
    law_state (blend_law hm (u := u l)
      ⟨(hu l le_rfl).1,(hu l le_rfl).2.le.trans hr1⟩)
  have hp : Exact (fun i => tensorPowerMat (X i) b) (E 0) := by
    simpa [E,u] using hb'
  refine exact_trans (exact_kron hp (exact_id (fun i => tensorPowerMat (V i) l)))
    (calibration_iterate E V Y l he ?_)
  intro j hj
  have heq : u (j+1) = u j + δ := by
    unfold u
    push_cast
    ring
  unfold E
  rw [heq]
  exact h _ (hu j hj.le).1 (hu j hj.le).2

end DirectionalCalibration
