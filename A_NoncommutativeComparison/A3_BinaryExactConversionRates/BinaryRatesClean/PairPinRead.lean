import PairPinSupply
import QuantumErasure.Readout

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

variable {I : Type} [Fintype I] [DecidableEq I] {E F A : Sq I}
  {p q r s t : ℝ}

theorem select_strength (he : E.PosSemidef) (hf : F.PosSemidef) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - (t • E + t • F)).PosSemidef := by
  let u := (E + F).trace.re
  have hu : 0 ≤ u := (Complex.nonneg_iff.mp (he.add hf).trace_nonneg).1
  have h : 1 < u + 2 := by linarith
  have pos : 0 < u + 2 := by linarith
  refine ⟨(u+2)⁻¹,inv_pos.mpr pos,inv_lt_one_of_one_lt₀ h,?_⟩
  have le := (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one (he.add hf))
  change E + F ≤ u • (1:Sq I) at le
  rw [← smul_add]
  apply Matrix.le_iff.mp
  apply (smul_le_smul_of_nonneg_left le (inv_pos.mpr pos).le).trans
  rw [smul_smul]
  exact (smul_le_smul_of_nonneg_right ((inv_mul_le_iff₀ pos).mpr (by linarith : u ≤ (u+2)*1))
    (show 0 ≤ (1:Sq I) from Matrix.PosSemidef.one.nonneg)).trans_eq (one_smul ℝ _)

abbrev Register := (Unit ⊕ Unit) ⊕ Unit

def effects (E F : Sq I) (t : ℝ) : Register → Sq I
  | .inl (.inl _) => t • E
  | .inl (.inr _) => t • F
  | .inr _ => 1 - (t • E + t • F)

theorem read_three {Φ : CPTPMap I Register}
    (h : ∀ X, Φ.apply X = diagonal (fun i => (effects E F t i * X).trace))
    (sa : IsQuantumState A) (a : (E*A).trace = (p:ℂ)) (b : (F*A).trace = (r:ℂ)) (z : p+r = 1) :
    Φ.apply A = fromBlocks (t • fromBlocks (p • (1:Sq Unit)) 0 0 (r • (1:Sq Unit)))
      0 0 ((1-t) • (1:Sq Unit)) := by
  have g : ((1 - (t • E + t • F))*A).trace = ((1-t:ℝ):ℂ) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
      trace_sub,trace_add,trace_smul,trace_smul,sa.2,a,b,← smul_add,← Complex.ofReal_add,z]
    simp [Complex.real_smul]
  rw [h]
  ext ((⟨⟩|⟨⟩)|⟨⟩) ((⟨⟩|⟨⟩)|⟨⟩) : 1 <;>
    simp [effects,Matrix.smul_mul,trace_smul,a,b,g,Complex.real_smul]

theorem label_read {X : Packet (Fin 2)} (n : N (tag X))
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (a : p+r = 1) (b : q+s = 1)
    {E F : Sq X.D} (he : E.PosSemidef) (hf : F.PosSemidef)
    (e : (E*X.val 0).trace = (p:ℂ)) (f : (F*X.val 0).trace = (r:ℂ))
    (g : (E*X.val 1).trace = (q:ℂ)) (j : (F*X.val 1).trace = (s:ℂ)) :
    ∃ k : ℝ≥0, 0 < k ∧ k < 1 ∧
      Rel (tag X) (k • (label p q hp hq + label r s hr hs) + (1-k) • (1:Space)) := by
  obtain ⟨t,ht,lt,le⟩ := select_strength he hf
  have pos : ∀ i, (effects E F t i).PosSemidef := by
    rintro ((_|_)|_)
    · exact he.smul ht.le
    · exact hf.smul ht.le
    · exact le
  have sum : ∑ i, effects E F t i = 1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [effects]
  obtain ⟨Φ,h⟩ := QuantumErasure.channel_of_effects _ pos sum
  let k : ℝ≥0 := ⟨t,ht.le⟩
  have hk : 0 < k := NNReal.coe_pos.mp ht
  have ku : k < 1 := NNReal.coe_lt_coe.mp lt
  refine ⟨k,hk,ku,?_⟩
  change Rel (tag X) (k • tag ((labelRow p q hp hq).sum (labelRow r s hr hs)) +
    (1-k) • tag (Packet.one (Fin 2)))
  rw [smul_tag hk,smul_tag (tsub_pos_of_lt ku)]
  have st := (normal_tag X).mp n
  have m : ((1-k:ℝ≥0):ℝ) = 1-t := NNReal.coe_sub ku.le
  apply rel_tag.mpr
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · have u := read_three h (st 0) e f a
    rw [← m] at u
    exact u
  · have u := read_three h (st 1) g j b
    rw [← m] at u
    exact u

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.select_strength
#print axioms PinnedRates.Faithful.effects
#print axioms PinnedRates.Faithful.read_three
#print axioms PinnedRates.Faithful.label_read