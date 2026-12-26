import QuantumDivergenceIdentification.ReadingLaws
import QuantumDivergenceIdentification.SquareReadings
import QuantumDivergenceIdentification.FlagParameters
import QuantumCommon.AtCompare

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped ENNReal Kronecker MatrixOrder ComplexOrder
open ArcRates WordFixed
set_option maxHeartbeats 900000

variable {u : Rows}

def onSector (u : Rows) (f : Rows → ℝ) (x : Sector u) : ℝ := f x.val

def observed (u : Rows) (P : Set (Rows → ℝ)) : Set (Sector u → ℝ) :=
  {g | ∃ f ∈ P, g = onSector u f ∧ ∃ y : Sector u, 0 < f y.val}

structure Reading (u : Rows) (f : Rows → ℝ) : Prop where
  additive : DivergenceBarycenter.Additive (sectorSystem u) (onSector u f)
  flag : 0 < f u → ∃ t, binaryLaw (sectorFlag u) (normalize (sectorSystem u) (onSector u f)) t

theorem sector_add {g : Sector u → ℝ} (hz : g (sectorBlank u) = 0)
    (hm : ∀ x y : Sector u, g (sectorProduct x y) = g x + g y) :
    DivergenceBarycenter.Additive (sectorSystem u) g := by
  refine ⟨hz,hm,fun x n => ?_⟩
  change g (sectorPower x n) = _
  induction n with
  | zero => rw [sectorPower,hz,Nat.cast_zero,zero_mul]
  | succ n ih => rw [sectorPower,hm,ih,Nat.cast_succ,add_mul,one_mul]

theorem LogReading.reading {f : Rows → ℝ} (h : LogReading u f) : Reading u f := by
  obtain ⟨c,Q,hc,hz,hq,hm,hf⟩ := h
  constructor
  · apply sector_add
    · change f Rows.blank = 0
      rw [(hq Rows.blank (sectorBlank u).property).2,hz,Real.log_one,mul_zero]
    intro x y
    obtain ⟨a,b⟩ := hq x.val x.property
    obtain ⟨d,e⟩ := hq y.val y.property
    have z : f (x.val.product y.val) = c * Real.log (Q (x.val.product y.val)) :=
      (hq _ (sectorProduct x y).property).2
    change f (x.val.product y.val) = f x.val + f y.val
    rw [z,hm _ _ x.property y.property,Real.log_mul a.ne' d.ne',mul_add,b,e]
  · intro pos
    refine ⟨((f u/c : ℝ) : EReal),fun x y p hp => ?_⟩
    obtain ⟨a,b⟩ := hq x.val x.property
    obtain ⟨d,e⟩ := hq y.val y.property
    apply logarithm_mix hc pos a d hp b e
    have z := (hq _ (sectorFlag u p x y).property).2
    unfold onSector
    rw [sectorFlag_value hp,hf _ _ x.property y.property] at z
    rw [sectorFlag_value hp]
    exact z

theorem square_blank {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    atG Rows.blank.val s t = 0 := by
  let b := Rows.blank
  have eq : place (b.product b) = place b := show (0:M) + 0 = 0 from zero_add _
  have h := place_eq.mp eq
  have nb : b.val 0 * b.val 1 ≠ 0 := by change (1 : Sq Unit) * 1 ≠ 0; simp
  have np : (b.product b).val 0 * (b.product b).val 1 ≠ 0 :=
    (profile_moves b (b.product b)).mp
      ((domain_pair b.state (b.product b).state).mp
        ⟨1,by rw [one_smul]; exact place_exact.mpr h.2⟩) |>.2.2.2.2 nb
  have e := le_antisymm (atG_dpi b.state (b.product b).state nb np h.2 hs ht)
    (atG_dpi (b.product b).state b.state np nb h.1 hs ht)
  rw [atG_product b b nb nb hs ht] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem square_reading (hn : u.val 0 * u.val 1 ≠ 0) {f : Rows → ℝ}
    (hf : f ∈ squareFamily) : Reading u f := by
  obtain ⟨s,t,hs,ht,rfl⟩ := hf
  have n (x : Sector u) : x.val.val 0 * x.val.val 1 ≠ 0 := x.property.2.2.2.2 hn
  constructor
  · exact sector_add (square_blank hs ht) fun x y => atG_product _ _ (n x) (n y) hs ht
  intro pos
  by_cases e : s+t = 0
  · have a : s = 0 := by linarith [hs.1,ht.1]
    have b : t = 0 := by linarith [hs.1,ht.1]
    subst s
    subst t
    refine ⟨⊥,fun x y p hp => ?_⟩
    change atG (sectorFlag u p x y).val.val 0 0 / atG u.val 0 0 = _
    rw [sectorFlag_value hp]
    exact (congrArg (· / atG u.val 0 0) (atG_blocks_zero _ _ (n x) (n y)
      hp)).trans (minimum_mix _ _ p pos)
  refine ⟨((atG u.val s t / -(s+t) : ℝ) : EReal),fun x y p hp => ?_⟩
  have eq (z : ℝ) : z = -(s+t) * Real.log (Real.exp (-z / (s+t))) := by
    rw [Real.log_exp]
    field_simp
  change atG (sectorFlag u p x y).val.val s t / atG u.val s t = _
  rw [sectorFlag_value hp]
  exact logarithm_mix (neg_ne_zero.mpr e) pos (Real.exp_pos _) (Real.exp_pos _)
    hp (eq _) (eq _) (atG_blocks _ _ (n x) (n y) hs ht hp e)

end QuantumDivergenceIdentification
