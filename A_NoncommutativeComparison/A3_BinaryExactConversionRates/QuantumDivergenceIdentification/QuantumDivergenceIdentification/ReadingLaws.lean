import QuantumDivergenceIdentification.RowFlags
import QuantumDivergenceIdentification.Passage
import SquareValues

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped ENNReal Kronecker MatrixOrder ComplexOrder
open ArcRates WordFixed
set_option maxHeartbeats 900000

def readRatios (P : Set (Rows → ℝ)) (x y : Rows) : Set ℝ :=
  {r | ∃ f ∈ P, 0 < f y ∧ r = f x / f y}

def squareFamily : Set (Rows → ℝ) :=
  {f | ∃ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
    f = fun x => atG x.val u v}

theorem square_ratios (x y : Rows) :
    SlopeForms.squareValues x.val y.val = readRatios squareFamily x y := by
  ext r
  constructor
  · rintro ⟨a,b,ha,hb,h,e⟩
    exact ⟨_,⟨a,b,ha,hb,rfl⟩,h,e⟩
  rintro ⟨f,⟨a,b,ha,hb,rfl⟩,h,e⟩
  exact ⟨a,b,ha,hb,h,e⟩

theorem readRatios_union (P Q : Set (Rows → ℝ)) (x y : Rows) :
    readRatios (P ∪ Q) x y = readRatios P x y ∪ readRatios Q x y := by
  ext r
  simp only [readRatios,Set.mem_ofPred_eq,Set.mem_union]
  aesop

def LogReading (u : Rows) (f : Rows → ℝ) : Prop :=
  ∃ (c : ℝ) (Q : Rows → ℝ), c ≠ 0 ∧ Q Rows.blank = 1 ∧
    (∀ x, profile u ≤ profile x → 0 < Q x ∧ f x = c * Real.log (Q x)) ∧
    (∀ x y, profile u ≤ profile x → profile u ≤ profile y →
      Q (x.product y) = Q x * Q y) ∧
    (∀ x y, profile u ≤ profile x → profile u ≤ profile y →
      ∀ (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1),
      Q (rowFlag p hp x y) = p * Q x + (1-p) * Q y)

def sectorBlank (u : Rows) : Sector u :=
  ⟨Rows.blank,(reach u Rows.blank).mp (physicalOrder.domain (place u)).zero_mem⟩

def sectorRef (u : Rows) : Sector u := ⟨u,le_rfl⟩

variable {u : Rows}

def sectorProduct (x y : Sector u) : Sector u :=
  ⟨x.val.product y.val,(reach u _).mp ((physicalOrder.domain (place u)).add_mem
    ((reach _ _).mpr x.property) ((reach _ _).mpr y.property))⟩

def sectorFlag (u : Rows) (p : ℝ) (x y : Sector u) : Sector u :=
  if hp : p ∈ Set.Ioo (0:ℝ) 1 then
    ⟨rowFlag p hp x.val y.val,flag_profile x.property y.property hp⟩
  else x

theorem sectorFlag_value {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (x y : Sector u) :
    (sectorFlag u p x y).val = rowFlag p hp x.val y.val := by
  rw [sectorFlag,dite_eq_left hp]

def sectorPower (x : Sector u) : ℕ → Sector u
  | 0 => sectorBlank u
  | n+1 => sectorProduct (sectorPower x n) x

theorem power_place (x : Sector u) (n : ℕ) :
    place (sectorPower x n).val = n • place x.val := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul,← ih]
    rfl

def sectorSystem (u : Rows) : System (Sector u) where
  unit := sectorBlank u
  ref := sectorRef u
  prod := sectorProduct
  pow := sectorPower
  step x y := R (place x.val) (place y.val)
  drop x := NestTensor.drop _
  prepare x := by
    obtain ⟨n,h⟩ := (reach u x.val).mpr x.property
    refine ⟨n,?_⟩
    rw [power_place]
    exact h
  erase x := by
    change R (place x.val + place u) (place u)
    simpa using NestTensor.join (NestTensor.drop (place x.val)) (NestTensor.refl (place u))
  attach x y h := NestTensor.join h (NestTensor.refl (place u))
  repeatStep x y h := by
    rw [power_place,power_place,one_smul,one_smul]
    exact h

theorem sector_attach (x : Sector u) :
    profile (x.val.product u) = profile u := by
  apply le_antisymm
  · refine (reach _ _).mp ⟨1,?_⟩
    rw [one_smul]
    exact (sectorSystem u).erase x
  · exact (sectorProduct x (sectorRef u)).property

theorem sector_rate (x y : Sector u) :
    rate (sectorSystem u) x y = NestOrder.span R (place x.val) (place y.val) := by
  unfold rate NestOrder.span
  refine iSup_congr fun n => iSup_congr fun hn => iSup_congr fun m => ?_
  change (⨆ (_ : R (place (sectorPower x n).val) (place (sectorPower y m).val)), ENNReal.ofReal ((m:ℝ)/n)) = _
  rw [power_place,power_place]

end QuantumDivergenceIdentification
