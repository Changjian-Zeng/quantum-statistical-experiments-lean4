import RowForms
import RowMeans

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

structure Mask (T : Type) [Fintype T] where
  w : Weights T
  C : Set T
  sub : ∀ i, w.w i ≠ 0 → i ∈ C

def seen (m : Mask T) (X : Table T) (a : X.I) := ∀ i ∈ m.C, 0 < X.row i a

def mass (m : Mask T) (X : Table T) (a : X.I) :=
  if seen m X a then Real.exp (meanLog m.w (column X a)) else 0

def low (m : Mask T) (X : Table T) := ∑ a, mass m X a

theorem mask_present {m : Mask T} {X : Table T} {a : X.I} (h : seen m X a) :
    present m.w (column X a) := fun i hi => h i (m.sub i hi)

theorem low_pos (m : Mask T) {X : Table T} (h : shared X) : 0 < low m X := by
  obtain ⟨a,ha⟩ := h
  refine Finset.sum_pos' (fun b _ => ?_) ⟨a,Finset.mem_univ a,?_⟩
  · unfold mass
    split <;> positivity
  have e : seen m X a := fun i _ => lt_of_le_of_ne (X.nonneg i a) (ha i).symm
  rw [mass,ite_eq_left e]
  exact Real.exp_pos _

theorem seen_pair (m : Mask T) (X Y : Table T) (a : X.I) (b : Y.I) :
    seen m (tensor X Y) (a,b) ↔ seen m X a ∧ seen m Y b := by
  refine ⟨fun h => ⟨fun i hi => ?_,fun i hi => ?_⟩,fun h i hi =>
    mul_pos (h.1 i hi) (h.2 i hi)⟩
  · exact pos_of_mul_pos_left (h i hi) (Y.nonneg _ _)
  exact pos_of_mul_pos_right (h i hi) (X.nonneg _ _)

theorem low_product (m : Mask T) (X Y : Table T) :
    low m (tensor X Y) = low m X * low m Y := by
  unfold low
  rw [tensor_sum X Y,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : seen m X a
  · by_cases hb : seen m Y b
    · simp only [mass,seen_pair,ha,hb,and_self,ite_true]
      rw [← Real.exp_add,← mean_product (mask_present ha) (mask_present hb)]
      rfl
    simp [mass,seen_pair,hb]
  simp [mass,seen_pair,ha]

theorem low_mono (m : Mask T) {X Y : Table T} (h : weaker Y X) : low m X ≤ low m Y := by
  obtain ⟨K,p,s,r⟩ := h
  unfold low
  rw [← push_sum s (mass m X)]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : seen m Y b
  · let E := Real.exp (meanLog m.w (column Y b))
    calc
      _ ≤ ∑ a, K b a * ratio m.w (column X a) (column Y b) * E := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (p _ _)
        by_cases ha : seen m X a
        · rw [mass,ite_eq_left ha,← div_le_iff₀ (show 0 < E from Real.exp_pos _)]
          simpa [E,Real.exp_sub] using mean_ratio (mask_present ha) (mask_present hb)
        rw [mass,ite_eq_right ha]
        exact mul_nonneg (ratio_pos _ (fun i => X.nonneg i a) (fun i => Y.nonneg i b))
          (Real.exp_pos _).le
      _ = mass m Y b := by
        rw [← Finset.sum_mul,ratio_sum m.w X Y K r b (mask_present hb),one_mul,
          mass,ite_eq_left hb]
  rw [mass,ite_eq_right hb]
  refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
  rcases (p b a).eq_or_lt with he|hk
  · rw [← he,zero_mul]
  have hn : ¬ seen m X a := fun ha => hb (fun i hi => push_pos (X := X) (Y := Y)
    p r hk (ha i hi))
  rw [mass,ite_eq_right hn,mul_zero]

theorem mask_form (X : Table T) (m : Mask T) : Form X (fun Y => -Real.log (low m Y)) := by
  refine ⟨fun Y hy Z hz e => neg_le_neg (Real.log_le_log (low_pos m hz.2)
    (low_mono m (X := Z) (Y := Y) e)),?_⟩
  intro Y hy Z hz
  rw [low_product,Real.log_mul (low_pos m hy.2).ne' (low_pos m hz.2).ne',neg_add]

end RowSpectrum

#print axioms RowSpectrum.Mask
#print axioms RowSpectrum.seen
#print axioms RowSpectrum.mass
#print axioms RowSpectrum.low
#print axioms RowSpectrum.mask_present
#print axioms RowSpectrum.low_pos
#print axioms RowSpectrum.seen_pair
#print axioms RowSpectrum.low_product
#print axioms RowSpectrum.low_mono
#print axioms RowSpectrum.mask_form
