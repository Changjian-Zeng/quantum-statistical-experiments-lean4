import QuantumSpectral.RegMean
import QuantumSpectral.RegTranslate
import QuantumSpectral.RegAG
import QuantumSpectral.RegWeightIff

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

theorem reg_read_mono {U V : Space d} {f : Space d → ℝ} (hf : Trial d n f)
    (px : X.PosSemidef) (py : Y.PosSemidef) (pu : U.PosSemidef) (pv : V.PosSemidef)
    (a : X ≤ U) (b : Y ≤ V) (hh : h ∈ Icc (0:ℝ) 1) :
    f X ^ (1-h) * f Y ^ h ≤ f U ^ (1-h) * f V ^ h :=
  mul_le_mul (Real.rpow_le_rpow (hf.nonneg px) (hf.order px pu a) (sub_nonneg.mpr hh.2))
    (Real.rpow_le_rpow (hf.nonneg py) (hf.order py pv b) hh.1)
    (Real.rpow_nonneg (hf.nonneg py) _) (Real.rpow_nonneg (hf.nonneg pu) _)

theorem reg_increase (X : Space d) {e : ℝ} (p : 0 < e) : X ≤ regAdd X e :=
  le_add_of_nonneg_right (Matrix.PosSemidef.one.smul p.le).nonneg

theorem weighted_iff (px : X.PosSemidef) (py : Y.PosSemidef) (pm : M.PosSemidef)
    (hh : h ∈ Icc (0:ℝ) 1) :
    M ≤ weightedMean X Y h ↔ ∀ n (f : Space d → ℝ), Trial d n f →
      f M ≤ f X ^ (1-h) * f Y ^ h := by
  constructor
  · intro le n f hf
    exact (hf.order pm (weighted_pos px py hh) le).trans
      (reg_ag_limit hh (weighted_arc px py hh) hf)
  intro k
  have c : IsClosed {Z : Space d | M ≤ Z} := isClosed_Ici
  apply c.mem_of_tendsto (weighted_limit px py hh)
  filter_upwards [self_mem_nhdsWithin] with e pe
  have a := reg_add_pd px pe
  have b := reg_add_pd py pe
  exact reg_dom_pd a b pm hh (fun n f hf => (k n f hf).trans
    (reg_read_mono hf px py a.posSemidef b.posSemidef (reg_increase _ pe)
      (reg_increase _ pe) hh))

theorem weighted_domination (px : X.PosSemidef) (py : Y.PosSemidef) :
    M ∈ bareRegion {X,Y} ↔ M.PosSemidef ∧ ∃ h ∈ Icc (0:ℝ) 1, M ≤ weightedMean X Y h := by
  constructor
  · intro a
    obtain ⟨t,ht,k⟩ := reg_weight px py a
    exact ⟨a.1,t,ht,(weighted_iff px py a.1 ht).mpr k⟩
  rintro ⟨pm,t,ht,k⟩
  exact (reg_weight_iff px py pm).mpr ⟨t,ht,(weighted_iff px py pm ht).mp k⟩

end QuantumSpectral

#print axioms QuantumSpectral.reg_read_mono
#print axioms QuantumSpectral.reg_increase
#print axioms QuantumSpectral.weighted_iff
#print axioms QuantumSpectral.weighted_domination
