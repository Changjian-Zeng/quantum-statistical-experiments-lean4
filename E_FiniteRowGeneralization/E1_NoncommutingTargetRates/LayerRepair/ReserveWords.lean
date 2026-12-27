import ReserveEmission

/-! Append single letters and use a geometric expansion to append an
entire group with the all-replacement term removed. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker

variable {ι I : Type} [Fintype I] [DecidableEq I] {Y B : ι → Sq I} {t : ℕ} {a : ℝ}

def reserveSeed (Y B : ι → Sq I) (t : ℕ) (a x : ℝ) (i : ι) :=
  (a^(t+1) • tensorPowerMat (B i) (t+1) + x •
    (tensorPowerMat ((1-a) • Y i + a • B i) (t+1) -
      a^(t+1) • tensorPowerMat (B i) (t+1))) ⊗ₖ tensorPowerMat (B i) (t-1)

namespace ReserveStep

theorem original (Y B : ι → Sq I) (t : ℕ) :
    ReserveStep Y B t 1 (fun i => tensorPowerMat (Y i) 1) := by
  intro L _ _ m M v s hs
  have p := (v s hs).kron (RowEmission.retain Y 1)
  rw [show m+s+1 = m+1+s by omega] at p
  let e : ((L × (Fin 1 → I)) × (Fin s → I)) ≃ ((L × (Fin s → I)) × (Fin 1 → I)) :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun x => ((x.1.1,x.2),x.1.2),fun _ => rfl,fun _ => rfl⟩
  refine (p.rearrange e).congr fun i => ?_
  ext x y : 1
  simp only [submatrix_apply,e,Equiv.coe_fn_mk,kroneckerMap_apply]
  exact mul_right_comm _ _ _

/-- At the last reserve count make a new group from t fresh inputs. -/
theorem replacement (ht : 0 < t) (p : plainBlocks Y B t t) :
    ReserveStep Y B t 1 (fun i => tensorPowerMat (B i) 1) := by
  intro L _ _ m M v s hs
  have w : RowEmission Y (m+(s+1)) (fun i => M i ⊗ₖ tensorPowerMat (B i) (s+1)) := by
    rcases (show s+1 ≤ t from hs).eq_or_lt with h|h
    · rw [h]
      exact (v.release ht).kron (RowEmission.of_exact p)
    · exact v _ h
  rw [show m+(s+1) = m+1+s by omega] at w
  let e := (Equiv.prodAssoc L (Fin 1 → I) (Fin s → I)).trans
    ((Equiv.refl L).prodCongr ((Equiv.prodComm _ _).trans (splitWord I s 1).symm))
  refine (w.rearrange e).congr fun i => ?_
  ext x y : 1
  rw [tensor_split]
  simp [e,kroneckerMap_apply]
  ring

theorem power {Z : ι → Sq I} (h : ReserveStep Y B t 1 (fun i => tensorPowerMat (Z i) 1))
    (n : ℕ) : ReserveStep Y B t (n+1) (fun i => tensorPowerMat (Z i) (n+1)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ((ih.kron h).rearrange (splitWord I (n+1) 1)).congr fun i => ?_
    rw [tensor_split (Z i) (n+1) 1]

theorem letter_scaled (h : ReserveStep Y B t 1 (fun i => tensorPowerMat (B i) 1))
    (ha : 0 ≤ a) : ReserveStep Y B t 1 (fun i => tensorPowerMat (a • B i) 1) := by
  refine (h.scale ha).congr fun i => ?_
  rw [RowEmission.power_scale,pow_one]

theorem tail (ht : 0 < t) (ha : a ∈ Set.Ioo (0:ℝ) 1) (p : plainBlocks Y B t t)
    (n : ℕ) : ReserveStep Y B t (n+1) (fun i =>
      tensorPowerMat ((1-a) • Y i + a • B i) (n+1) - tensorPowerMat (a • B i) (n+1)) := by
  let A i := (1-a) • Y i
  let C i := a • B i
  have u : ReserveStep Y B t 1 (fun i => tensorPowerMat (A i) 1) := by
    refine ((original Y B t).scale (sub_nonneg.mpr ha.2.le)).congr fun i => ?_
    rw [show A i = (1-a) • Y i from rfl,RowEmission.power_scale,pow_one]
  have v := (replacement ht p).letter_scaled ha.1.le
  have w : ReserveStep Y B t 1 (fun i => tensorPowerMat (A i + C i) 1) := by
    refine (u.add v).congr fun i => ?_
    rw [RowEmission.power_one_sum]
  induction n with
  | zero =>
    refine u.congr fun i => ?_
    rw [RowEmission.power_one_sum,add_sub_cancel_right]
  | succ n ih =>
    have r := (ih.kron w).add ((v.power n).kron u)
    refine (r.rearrange (splitWord I (n+1) 1)).congr fun i => ?_
    dsimp only [A,C]
    rw [tensor_split _ (n+1) 1,tensor_split (a • B i) (n+1) 1,
      RowEmission.power_one_sum]
    ext x y : 1
    simp only [submatrix_apply,Matrix.add_apply,Matrix.sub_apply,kroneckerMap_apply]
    ring

end ReserveStep
end QuantumCommon
