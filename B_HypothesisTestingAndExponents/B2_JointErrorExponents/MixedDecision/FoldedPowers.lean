import FoldedSimulation
import PowerTensor

noncomputable section
namespace MultipleDecisions
open Matrix Real ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d : ℕ}

open BlockDiagMemory

theorem folded_power_psd {n : ℕ} (C : WordFold d n) {P : Mat (Fin d)} (hp : P.PosSemidef) :
    (C.forward.apply (tensorPowerMat P n)).PosSemidef :=
  C.forward.apply_posSemidef (tensorPowerMat_posSemidef hp n)

theorem folded_power_closed (hd : 0 < d) (n : ℕ) :
    ∃ C : WordFold d n, ∀ P Q : Mat (Fin d), P.PosSemidef → Q.PosSemidef →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        squarePower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (squarePower P Q s)^n := by
  obtain ⟨B,hB⟩ := exists_symmetric_tensorPow_compression d n hd
  let e := (tupleEquivPow d n).symm
  let f := Equiv.refl (Fin B.D)
  obtain ⟨L,hL⟩ := relabel_cptp B.compress e f
  obtain ⟨R,hR⟩ := relabel_cptp B.recover f e
  have he (X : Mat (Fin d)) :
      tensorPowerMat X n = (matTensorPow X n).submatrix e e := by
    ext a b
    exact (matTensorPow_apply_tuple X n a b).symm
  have hi (X : Mat (Fin d)) : R.apply (L.apply (tensorPowerMat X n)) = tensorPowerMat X n := by
    rw [he,hL,hR,B.round_trip _ (matTensorPow_mem_symSubalg X n)]
  refine ⟨⟨B.D,B.hD_pos,hB,L,R,hi⟩,fun P Q hp hq s hs ht => ?_⟩
  change squarePower (L.apply (tensorPowerMat P n)) (L.apply (tensorPowerMat Q n)) s = _
  rw [he,he,hL,hL]
  exact square_fold_tensor B hp hq hs ht

theorem folded_power_exists (hd : 0 < d) (n : ℕ) :
    ∃ C : WordFold d n, ∀ P Q : Mat (Fin d), P.PosSemidef → Q.PosSemidef →
      ∀ s : ℝ, 0 < s → s < 1 →
        squarePower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (squarePower P Q s)^n := by
  obtain ⟨C,h⟩ := folded_power_closed hd n
  exact ⟨C,fun P Q hp hq s hs ht => h P Q hp hq s hs.le ht.le⟩

theorem folded_power_exists_pd (hd : 0 < d) (n : ℕ) :
    ∃ C : WordFold d n, ∀ P Q : Mat (Fin d), P.PosDef → Q.PosDef →
      ∀ s : ℝ, 0 < s → s < 1 →
        squarePower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (squarePower P Q s)^n := by
  obtain ⟨C,h⟩ := folded_power_exists hd n
  exact ⟨C,fun P Q hp hq => h P Q hp.posSemidef hq.posSemidef⟩

end MultipleDecisions
