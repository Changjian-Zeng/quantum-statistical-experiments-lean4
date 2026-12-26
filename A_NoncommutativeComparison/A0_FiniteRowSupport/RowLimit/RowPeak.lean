import RowDrift

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

theorem peak_exists (i : T) (w : Weights T) (X : Table T) :
    ∃ a, 0 < X.row i a ∧ ∀ b, 0 < X.row i b → shift i w X b ≤ shift i w X a := by
  obtain ⟨a,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((X.norm i).trans_ne one_ne_zero)
  let A := Finset.univ.filter fun b => 0 < X.row i b
  have ha : a ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_le_of_ne (X.nonneg _ _) h.symm⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image A (shift i w X) ⟨a,ha⟩
  exact ⟨c,(Finset.mem_filter.mp hc).2,
    fun b hb => hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)⟩

def peak (i : T) (w : Weights T) (X : Table T) :=
  shift i w X (peak_exists i w X).choose

theorem peak_spec (i : T) (w : Weights T) (X : Table T) :
    ∃ a, 0 < X.row i a ∧ peak i w X = shift i w X a :=
  ⟨_,(peak_exists i w X).choose_spec.1,rfl⟩

theorem shift_le (w : Weights T) {a : X.I} (ha : 0 < X.row i a) :
    shift i w X a ≤ peak i w X := (peak_exists i w X).choose_spec.2 a ha

theorem peak_product (hx : admits i w X) (hy : admits i w Y) :
    peak i w (tensor X Y) = peak i w X + peak i w Y := by
  apply le_antisymm
  · obtain ⟨a,h,e⟩ := peak_spec i w (tensor X Y)
    change X.I × Y.I at a
    obtain ⟨a,b⟩ := a
    have ha := pos_of_mul_pos_left (show 0 < X.row i a * Y.row i b from h) (Y.nonneg _ _)
    have hb := pos_of_mul_pos_right (show 0 < X.row i a * Y.row i b from h) (X.nonneg _ _)
    rw [e,shift_pair hx hy ha hb]
    exact add_le_add (shift_le w ha) (shift_le w hb)
  obtain ⟨a,ha,ea⟩ := peak_spec i w X
  obtain ⟨b,hb,eb⟩ := peak_spec i w Y
  rw [ea,eb,← shift_pair hx hy ha hb]
  exact shift_le w (mul_pos ha hb)

theorem peak_form (h : admits i w X) : Form X (peak i w) := by
  refine ⟨?_,fun _ hy _ hz => peak_product (admits_domain h hy) (admits_domain h hz)⟩
  rintro Y hy Z hz ⟨K,p,s,r⟩
  obtain ⟨b,hb,eb⟩ := peak_spec i w Y
  rw [eb]
  apply le_of_mul_le_mul_left _ hb
  refine (shift_sum (admits_domain h hz) (admits_domain h hy) p r b).trans ?_
  rw [← r i b,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  rcases (Z.nonneg i a).eq_or_lt with e|ha
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (shift_le w ha) (mul_nonneg (p _ _) ha.le)

end RowSpectrum

#print axioms RowSpectrum.peak_exists
#print axioms RowSpectrum.peak
#print axioms RowSpectrum.peak_spec
#print axioms RowSpectrum.shift_le
#print axioms RowSpectrum.peak_product
#print axioms RowSpectrum.peak_form
