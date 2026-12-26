import QuantumDivergenceIdentification.Families
import PinDiffBase

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 2000000

open PinnedRates AnchorLift AnchorRates
open scoped NNReal

theorem pin_weighted {L : Type} {w : L → ℝ} {hw : OpenPowers w}
    (d : PinDifferential hw) (X Y : Packet (Option L)) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    d.read ((scale w ha X).sum (scale w hb Y)) = (a:ℝ) * d.read X + (b:ℝ) * d.read Y := by
  rw [d.read_sum,d.read_scale,d.read_scale]

theorem square_log {u : Rows} (hn : u.val 0 * u.val 1 ≠ 0)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (ne : s+t ≠ 0) :
    LogReading u (fun x => atG x.val s t) := by
  let q (x : Rows) := exp (-atG x.val s t / (s+t))
  have n (x : Rows) (h : profile u ≤ profile x) : x.val 0 * x.val 1 ≠ 0 := h.2.2.2.2 hn
  refine ⟨-(s+t),q,neg_ne_zero.mpr ne,by simp [q,square_blank hs ht],?_,?_,?_⟩
  · intro x _
    refine ⟨exp_pos _,?_⟩
    unfold q
    rw [log_exp]
    field_simp
  · intro x y hx hy
    unfold q
    rw [atG_product x y (n x hx) (n y hy) hs ht,neg_add,add_div,exp_add]
  · intro x y hx hy p hp
    have h : atG (rowFlag p hp x y).val s t = -(s+t)*log (p*q x + (1-p)*q y) :=
      atG_blocks x y (n x hx) (n y hy) hs ht hp ne
    have v : 0 < p*q x + (1-p)*q y :=
      add_pos (mul_pos hp.1 (exp_pos _)) (mul_pos (sub_pos.mpr hp.2) (exp_pos _))
    change exp (-atG (rowFlag p hp x y).val s t / (s+t)) = _
    rw [h,neg_mul,neg_neg,mul_div_cancel_left₀ _ ne,exp_log v]

def Homogeneous (u : Rows) (f : Rows → ℝ) : Prop :=
  ∃ (c : ℝ) (Q : ℝ → Sector u → ℝ), c ≠ 0 ∧ Q 1 (sectorBlank u) = 1 ∧
    (∀ x, 0 < Q 1 x ∧ f x.val = c * log (Q 1 x)) ∧
    (∀ a x, Q a x = a * Q 1 x) ∧
    (∀ a b x y, Q (a*b) (sectorProduct x y) = Q a x * Q b y) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → ∀ x y,
      Q (a+b) (sectorFlag u (a/(a+b)) x y) = Q a x + Q b y)

theorem homogeneous_of_log {u : Rows} {f : Rows → ℝ} (h : LogReading u f) :
    Homogeneous u f := by
  obtain ⟨c,Q,hc,e,v,m,s⟩ := h
  refine ⟨c,fun a x => a*Q x.val,hc,(one_mul _).trans e,?_,?_,?_,?_⟩
  · intro x
    simp only [one_mul]
    exact v x.val x.property
  · intros; simp only [one_mul]
  · intro a b x y
    change a*b*Q (x.val.product y.val) = _
    rw [m _ _ x.property y.property]
    ring
  · intro a b ha hb x y
    have hp : a/(a+b) ∈ Ioo (0:ℝ) 1 :=
      ⟨by positivity,(div_lt_one (add_pos ha hb)).mpr (by linarith)⟩
    dsimp only
    rw [sectorFlag_value hp,s _ _ x.property y.property]
    field_simp
    ring

def MinimumReading (u : Rows) (f : Rows → ℝ) : Prop :=
  (∀ x, f x = atG x.val 0 0) ∧ ∀ (x y : Sector u) p hp,
    f (rowFlag p hp x.val y.val) = min (f x.val) (f y.val)

theorem generator_forms {u : Rows} {P : Set (Rows → ℝ)} (a : SectorInput u P) :
    ∀ f ∈ P, Homogeneous u f ∨ MinimumReading u f := by
  intro f hf
  rcases a.rules f hf with ⟨s,t,hs,ht,rfl⟩|h
  · by_cases ne : s+t = 0
    · have e : s = 0 := by linarith [hs.1,ht.1]
      have k : t = 0 := by linarith [hs.1,ht.1]
      subst s t
      exact Or.inr ⟨fun _ => rfl,fun x y _ hp => atG_blocks_zero _ _
        (x.property.2.2.2.2 a.nonorthogonal) (y.property.2.2.2.2 a.nonorthogonal) hp⟩
    exact Or.inl (homogeneous_of_log (square_log a.nonorthogonal hs ht ne))
  exact Or.inl (homogeneous_of_log h)

end QuantumDivergenceIdentification
