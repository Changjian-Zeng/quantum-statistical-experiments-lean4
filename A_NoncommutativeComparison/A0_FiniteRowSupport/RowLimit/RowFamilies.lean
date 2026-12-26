import RowMasked
import RowPeak
import RowPowered
import RowEntropy

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

def upward (X : Table T) (C : Set T) : Prop :=
  ∀ i ∈ C, ∀ j, contains (X.row i) (X.row j) → j ∈ C

def basic (X : Table T) (f : Table T → ℝ) : Prop :=
  (∃ m : Mask T, upward X m.C ∧ f = fun Z => -Real.log (low m Z)) ∨
  (∃ i w, admits i w X ∧ w.w i = 0 ∧
    ((∃ q : ℝ, 0 < q ∧ f = fun Z => Real.log (high i w q Z)) ∨
      f = peak i w ∨ f = drift i w))

def readings (X Y : Table T) : Set ℝ :=
  {a | Y ∈ domain X ∧ ∃ f, basic X f ∧ 0 < f X ∧ a = f Y / f X}

def rowRate (X Y : Table T) : ℝ≥0∞ :=
  if Y ∈ domain X then (sSup (ENNReal.ofReal '' readings X Y))⁻¹ else 0

def rowFormula (X Y : Table T) : ℝ≥0∞ :=
  ⨅ j : Family (fun t => diagLaw (X.row t)),
    rowRate (restrict X j.val) (restrict Y j.val)

theorem basic_form {f : Table T → ℝ} (h : basic X f) : Form X f := by
  rcases h with ⟨m,_,rfl⟩|⟨i,w,h,_,⟨q,hq,rfl⟩|rfl|rfl⟩
  · exact mask_form X m
  · exact high_form h hq
  · exact peak_form h
  exact drift_form h

theorem readings_sub (hx : shared X) : readings X Y ⊆ values X Y := by
  rintro _ ⟨hy,f,hf,h,rfl⟩
  exact ⟨hy,_,normalize hx (basic_form hf) h,rfl⟩

theorem rate_le_row (hx : shared X) : testRate X Y ≤ rowRate X Y := by
  unfold testRate rowRate
  split
  · exact ENNReal.inv_le_inv.mpr (sSup_le_sSup (Set.image_mono (readings_sub hx)))
  exact le_rfl

theorem upper (X Y : Table T) :
    CatalystCenterPetz.asymptoticRateOf (stochastic X.row Y.row) ≤ rowFormula X Y := by
  rw [rate]
  exact iInf_mono fun j => rate_le_row (shared_restrict X j)

theorem vanish {f : Table T → ℝ} (hx : shared X) (hf : Form X f)
    (h : f X = 0) (hy : Y ∈ domain X) : f Y = 0 := by
  obtain ⟨n,hn⟩ := (domain_iff hx).mp hy
  have hzero (n : ℕ) : f (word X n) = 0 := by
    induction n with
    | zero =>
      have e : point (word X 0) ≤ point X := by rw [point_word,zero_smul]; exact base _
      have d := domain_word hx (domain_origin hx) 0
      exact le_antisymm ((hf.mono _ d _ (domain_origin hx) e).trans_eq h) (form_pos hx hf d)
    | succ n ih =>
      have d := domain_word hx (domain_origin hx) n
      have e : point (word X (n+1)) ≤ point (tensor (word X n) X) := by
        rw [point_word,succ_nsmul,← point_add,point_word]
      have v := domain_word hx (domain_origin hx) (n+1)
      refine le_antisymm ((hf.mono _ v _ (domain_tensor hx d (domain_origin hx)) e).trans_eq ?_)
        (form_pos hx hf v)
      rw [hf.add _ d _ (domain_origin hx),h,ih,add_zero]
  rw [← point_word] at hn
  exact le_antisymm
    ((hf.mono _ hy _ (domain_word hx (domain_origin hx) n) hn).trans_eq (hzero n))
    (form_pos hx hf hy)

end RowSpectrum

#print axioms RowSpectrum.upward
#print axioms RowSpectrum.basic
#print axioms RowSpectrum.readings
#print axioms RowSpectrum.rowRate
#print axioms RowSpectrum.rowFormula
#print axioms RowSpectrum.basic_form
#print axioms RowSpectrum.readings_sub
#print axioms RowSpectrum.rate_le_row
#print axioms RowSpectrum.upper
#print axioms RowSpectrum.vanish
