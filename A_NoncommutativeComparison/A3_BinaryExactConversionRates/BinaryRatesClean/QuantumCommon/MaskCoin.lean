import QuantumCommon.EdgeRegion
import QuantumCommon.ScaledOrder
import QuantumErasure.Stochastic

/-! Bernoulli experiments. A stochastic map fixing p and sending t to q
is a mixture of the identity and the constant preparation with bias p. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

def bernLaw (u : ℝ) : Fin 2 → ℝ := ![u,1-u]

def bernState (u : ℝ) : Sq (Fin 2) := diagonal (fun j => (bernLaw u j : ℂ))

private theorem bern_nn {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : ∀ j, 0 ≤ bernLaw u j := by
  intro j
  fin_cases j
  · exact hu.1
  · exact sub_nonneg.mpr hu.2

theorem bern_state {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : IsQuantumState (bernState u) := by
  constructor
  · rw [bernState,posSemidef_diagonal_iff]
    exact fun j => Complex.nonneg_iff.mpr ⟨bern_nn hu j,rfl⟩
  · simp [bernState,bernLaw,trace_diagonal,Fin.sum_univ_two]

theorem bern_comm (u v : ℝ) : bernState u * bernState v = bernState v * bernState u := by
  unfold bernState
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  exact funext fun i => mul_comm _ _

theorem bern_profile {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (bernState u) (bernState v) s = edgeSeg u v s + edgeSeg (1-u) (1-v) s := by
  have e (w : ℝ) : bernState w = (1 : Sq (Fin 2)) *
      diagonal (fun j => (bernLaw w j : ℂ)) * (1 : Sq (Fin 2))ᴴ := by simp [bernState]
  rw [profile_eq isUnit_one (bern_nn hu) (bern_nn hv) (e u) (e v) hs]
  by_cases h : 0 < u ∧ 0 < v <;> by_cases g : u < 1 ∧ v < 1 <;>
    simp [edgeSeg,pressure,Fin.sum_univ_two,sharedWeight,sharedRatio,colMass,bernLaw,h,g]

theorem bern_channel (p q t : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (ht : t ≤ 1) :
    Exact (binaryRows (bernState p) (bernState t)) (binaryRows (bernState p) (bernState q)) := by
  have hp1 : p ≤ 1 := hpq.trans (hqt.trans ht)
  obtain ⟨r,hr0,hr1,he⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r*(t-p) = q-p := by
    rcases (hpq.trans hqt).eq_or_lt with h | h
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    · have hg := sub_pos.mpr h
      exact ⟨(q-p)/(t-p),div_nonneg (sub_nonneg.mpr hpq) hg.le,
        (div_le_one hg).mpr (by linarith),div_mul_cancel₀ _ hg.ne'⟩
  let K := fun (j i : Fin 2) => (if i = j then r else 0) + (1-r)*bernLaw p j
  have hn : ∀ j i, 0 ≤ K j i := by
    intro j i
    apply add_nonneg _ (mul_nonneg (sub_nonneg.mpr hr1) (bern_nn ⟨hp,hp1⟩ j))
    split
    · exact hr0
    · exact le_rfl
  have hsum : ∀ i, ∑ j, K j i = 1 := by
    intro i
    fin_cases i <;> simp [K,bernLaw,Fin.sum_univ_two] <;> ring
  have hk (x : ℝ) (j : Fin 2) :
      ∑ i, K j i * bernLaw x i = bernLaw (p + r*(x-p)) j := by
    fin_cases j <;> simp [K,bernLaw,Fin.sum_univ_two] <;> ring
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel K hn hsum
  have hall (x : ℝ) : Φ.apply (bernState x) = bernState (p + r*(x-p)) := by
    simp only [bernState,hΦ,hk]
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · simpa [binaryRows] using hall p
  · simpa [binaryRows,he] using hall t

private theorem single_exact {X Y : Fin 2 → Sq (Fin 2)} (h : Exact X Y) : plainBlocks X Y 1 1 := by
  let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
    ⟨fun f => f 0, fun x _ => x, fun f => funext fun j => congrArg f (Subsingleton.elim 0 j),
      fun _ => rfl⟩
  have he (A : Sq (Fin 2)) : A.submatrix e e = tensorPowerMat A 1 := by
    ext x y
    simp [e,tensorPowerMat_apply]
  simpa only [plainBlocks,Exact,he] using (common_relabel_iff e e X Y).mp h

theorem bern_mono (p q t : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (ht : t ≤ 1) :
    commonRoot (bernState p) (bernState t) ≤ commonRoot (bernState p) (bernState q) := by
  have hp' := bern_state (u := p) ⟨hp,hpq.trans (hqt.trans ht)⟩
  have hq' := bern_state (u := q) ⟨hp.trans hpq,hqt.trans ht⟩
  have ht' := bern_state (u := t) ⟨hp.trans (hpq.trans hqt),ht⟩
  have h := ordinary_shared (single_exact (bern_channel p q t hp hpq hqt ht))
  simpa only [pow_one] using singular_root_order hp' ht' hp' hq' zero_lt_one zero_lt_one h

end QuantumCommon