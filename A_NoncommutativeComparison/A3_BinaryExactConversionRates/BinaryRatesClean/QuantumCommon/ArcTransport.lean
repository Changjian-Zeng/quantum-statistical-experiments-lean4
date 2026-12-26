import UseExchange

/-! Transfer a circular pair of polynomial inequalities by congruence. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

variable {f : ℂ → Sq ι} {L U T S : Sq ι}

def ArcBand (f : ℂ → Sq ι) (L U : Sq ι) : Prop :=
  L.PosSemidef ∧ U.PosSemidef ∧
  ∃ P Q : ι → ι → Polynomial ℂ, indexDegree_evalMat P 0 = 1 ∧
    indexDegree_evalMat Q 0 = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 →
      (f z - (indexDegree_evalMat P z)ᴴ * L * indexDegree_evalMat P z).PosSemidef ∧
      (U - (indexDegree_evalMat Q z)ᴴ * f z * indexDegree_evalMat Q z).PosSemidef

def arcTransport (T S : Sq ι) (P : ι → ι → Polynomial ℂ) (i j : ι) : Polynomial ℂ :=
  ∑ b, (∑ a, Polynomial.C (T i a) * P a b) * Polynomial.C (S b j)

omit [DecidableEq ι] in
theorem arcTransport_eval (T S : Sq ι) (P : ι → ι → Polynomial ℂ) (z : ℂ) :
    indexDegree_evalMat (arcTransport T S P) z = T * indexDegree_evalMat P z * S := by
  ext i j : 1
  simp only [indexDegree_evalMat,arcTransport,Matrix.of_apply,Matrix.mul_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]

theorem arcTransport_order (h : S * T = 1) (P X Y : Sq ι)
    (he : (X - Pᴴ * Y * P).PosSemidef) :
    (Sᴴ * X * S - (T * P * S)ᴴ * (Sᴴ * Y * S) * (T * P * S)).PosSemidef := by
  have v : Tᴴ * Sᴴ = 1 := by rw [← conjTranspose_mul,h,conjTranspose_one]
  have e := he.conjTranspose_mul_mul_same S
  rw [Matrix.mul_sub,Matrix.sub_mul] at e
  have aux : (T * P * S)ᴴ * (Sᴴ * Y * S) * (T * P * S) =
      Sᴴ * (Pᴴ * Y * P) * S := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tᴴ Sᴴ,v,Matrix.one_mul,← Matrix.mul_assoc S T,h,Matrix.one_mul]
  rwa [aux]

theorem arcBand_transport (h : S * T = 1) (g : T * S = 1) (he : ArcBand f L U) :
    ArcBand (fun z => Sᴴ * f z * S) (Sᴴ * L * S) (Sᴴ * U * S) := by
  obtain ⟨hl,hu,P,Q,hp,hq,hb⟩ := he
  refine ⟨hl.conjTranspose_mul_mul_same S, hu.conjTranspose_mul_mul_same S,
    arcTransport T S P,arcTransport T S Q,?_,?_,?_⟩
  · rw [arcTransport_eval,hp,Matrix.mul_one,g]
  · rw [arcTransport_eval,hq,Matrix.mul_one,g]
  intro z hz
  rw [arcTransport_eval,arcTransport_eval]
  exact ⟨arcTransport_order h _ _ _ (hb z hz).1,arcTransport_order h _ _ _ (hb z hz).2⟩

omit [DecidableEq ι] in
theorem arcBand_trace (S M : Sq ι) : (Sᴴ * M * S).trace = (S * Sᴴ * M).trace := by
  rw [trace_mul_cycle]

end QuantumCommon
