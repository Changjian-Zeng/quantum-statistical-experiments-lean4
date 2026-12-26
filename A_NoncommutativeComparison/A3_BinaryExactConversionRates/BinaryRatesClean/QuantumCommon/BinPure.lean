import QuantumCommon.BinChannel
import QuantumCommon.BinInterpolation

/-! Pure anchors allow a unit-norm slice of the Kraus family. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {H G E : Type} [Fintype H] [Fintype G] [Fintype E]
  [DecidableEq H] [DecidableEq G]
  {A : Sq H} {B : Sq G}
  {J : Matrix H Unit ℂ} {V : Matrix G Unit ℂ}

omit [Fintype G] [DecidableEq H] [DecidableEq G] in
lemma binPure_slice (C : E → Matrix G H ℂ) (w : E → ℂ)
    (hw : ∑ i, w i * star (w i) = 1) (ha : A.PosSemidef) :
    let K := ∑ i, w i • C i
    ((∑ i, C i * A * (C i)ᴴ) - K * A * Kᴴ).PosSemidef := by
  intro K
  have h (i : E) :
      (C i - star (w i) • K) * A * (C i - star (w i) • K)ᴴ =
        C i * A * (C i)ᴴ - (w i • C i) * A * Kᴴ -
        K * A * (w i • C i)ᴴ + (w i * star (w i)) • (K * A * Kᴴ) := by
    simp only [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_smul, smul_sub]
    abel
  have hp := Matrix.posSemidef_sum univ fun i _ =>
    ha.mul_mul_conjTranspose_same (C i - star (w i) • K)
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_smul, hw, one_smul,
    ← Matrix.sum_mul, ← Matrix.mul_sum, ← conjTranspose_sum] at hp
  change ((∑ i, C i * A * (C i)ᴴ) - K * A * Kᴴ - K * A * Kᴴ + K * A * Kᴴ).PosSemidef at hp
  rwa [sub_add_cancel] at hp

/-- Extract the environment coefficients by pairing the output with its
    specified unit column. The Kraus identity gives both normalizations. -/
theorem binPure_weights (T : CPTPMap H G) (hv : Vᴴ * V = 1)
    (ht : T.apply (J * Jᴴ) = V * Vᴴ) :
    ∃ w : Fin T.krausLen → ℂ, (∑ i, w i * star (w i)) = 1 ∧
      (∑ i, w i • T.kraus i) * J = V := by
  let w := fun i => ((T.kraus i * J)ᴴ * V) () ()
  have he (i) : (T.kraus i * J)ᴴ * V = w i • (1 : Sq Unit) := by
    ext a b
    cases a
    cases b
    simp [w]
  have hk : (∑ i, w i • T.kraus i) * J = V := by
    calc
      _ = T.apply (J * Jᴴ) * V := by
        rw [CPTPMap.apply, CPMap.apply, Matrix.sum_mul, Matrix.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have h : T.kraus i * (J * Jᴴ) * (T.kraus i)ᴴ * V =
            T.kraus i * J * ((T.kraus i * J)ᴴ * V) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [h, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = V := by rw [ht, Matrix.mul_assoc, hv, Matrix.mul_one]
  refine ⟨w, ?_, hk⟩
  have hm : ∑ i, (w i * star (w i)) • (1 : Sq Unit) = 1 := by
    calc
      _ = Vᴴ * ((∑ i, w i • T.kraus i) * J) := by
        rw [Matrix.sum_mul, Matrix.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have f := congrArg Matrix.conjTranspose (he i)
        rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
          conjTranspose_one] at f
        rw [Matrix.smul_mul, Matrix.mul_smul, f, mul_smul]
      _ = 1 := by rw [hk, hv]
  rw [← sum_smul] at hm
  simpa using congrArg (fun M : Sq Unit => M () ()) hm

theorem binPure_contract (T : CPTPMap H G) (ha : A.PosSemidef)
    (hv : Vᴴ * V = 1) (ht : T.apply (J * Jᴴ) = V * Vᴴ) :
    ∃ K : Matrix G H ℂ, K * J = V ∧ (1 - K * Kᴴ).PosSemidef ∧
      (T.apply A - K * A * Kᴴ).PosSemidef := by
  obtain ⟨w, hw, hk⟩ := binPure_weights T hv ht
  let K := ∑ i, w i • T.kraus i
  refine ⟨K,hk,?_,binPure_slice T.kraus w hw ha⟩
  have hw' : ∑ i, star (w i) * star (star (w i)) = 1 := by
    simpa only [star_star, mul_comm] using hw
  have hs := binPure_slice (fun i => (T.kraus i)ᴴ) (fun i => star (w i)) hw'
    (PosSemidef.one : (1 : Sq G).PosSemidef)
  have hK : (1 - Kᴴ * K).PosSemidef := by
    have he : Kᴴ = ∑ i, star (w i) • (T.kraus i)ᴴ := by
      simp only [K, conjTranspose_sum, conjTranspose_smul]
    simpa only [← he, Matrix.mul_one, conjTranspose_conjTranspose, T.trace_preserving] using hs
  have h := binChannel_contract (K := Kᴴ) (by rwa [conjTranspose_conjTranspose])
  rwa [conjTranspose_conjTranspose] at h

theorem binPure (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    (h : Exact ![A, J * Jᴴ] ![B, V * Vᴴ]) :
    ∀ t : ℝ, 0 < t → (Jᴴ * (A + t • (1 : Sq H))⁻¹ * J -
      Vᴴ * (B + t • (1 : Sq G))⁻¹ * V).PosSemidef := by
  obtain ⟨T, ht⟩ := h
  have he : T.apply A = B := ht 0
  obtain ⟨K,hk,hc,hd⟩ := binPure_contract (J := J) T ha hv (ht 1)
  rw [he] at hd
  exact (binInterpolation ha hb hj).mpr ⟨K,hk,hc,hd⟩

/-- No faithfulness assumption on either mixed row is required. -/
theorem binPure_iff (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) :
    Exact ![A, J * Jᴴ] ![B, V * Vᴴ] ↔
    ∀ t : ℝ, 0 < t → (Jᴴ * (A + t • (1 : Sq H))⁻¹ * J -
      Vᴴ * (B + t • (1 : Sq G))⁻¹ * V).PosSemidef := by
  refine ⟨binPure ha.1 hb.1 hj hv, ?_⟩
  intro h
  obtain ⟨K,hk,hc,hd⟩ := (binInterpolation ha.1 hb.1 hj).mp h
  obtain ⟨T,R,_,ht,he⟩ := binChannel_residual ha hb (c := 1)
    (hj.trans hv.symm) hk hc (by simpa using hd)
  simp only [Complex.ofReal_one, one_smul, sub_self, zero_smul] at he
  refine ⟨T, ?_⟩
  intro i
  fin_cases i
  · exact (sub_eq_zero.mp he).symm
  · have hm := ht 1
    rw [Matrix.mul_one, Matrix.mul_one] at hm
    exact hm

end QuantumCommon
