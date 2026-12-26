import FlagPatch
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


abbrev segment := Set.Icc (0:ℝ) 1

def Chart.regular (T : Chart K O) (W : Set ℝ) :=
  ∀ i, ContinuousOn (T.up i) W ∧ ContinuousOn (T.down i) W

def rowMoment (m : K → ℕ) (A : Chart K O) (s h t : ℝ) :=
  ∑ i, (factor s (m i*h) * (A.up i t).trace.re +
    factor s (-(m i:ℝ)*h) * (A.down i t).trace.re)

def rowImage (m : K → ℕ) (A : Chart K O) (s h t : ℝ) :=
  ∑ i, (exp ((m i:ℝ)*(s*h)) • A.up i t + exp (-(m i:ℝ)*(s*h)) • A.down i t)

structure RowAt (m : K → ℕ) (A : Chart K O) (U V : Matrix O O ℂ) (s h t : ℝ) : Prop where
  moment : rowMoment m A s h t = 0
  image : center V (rowImage m A s h t) = center V U
  balance : ∀ i, 0 < m i → t = 0 ∨ t = 1 →
    (A.up i t).trace.re = exp (-(m i:ℝ)*(s*h)) * (A.down i t).trace.re
  lower : t = 0 → ∀ i, 0 < m i → center V (A.up i t) = 0
  upper : t = 1 → ∀ i, 0 < m i → center V (A.down i t) = 0

structure Sector (I O : Type) where
  J : Type
  [finite : Fintype J]
  m : J → ℕ
  D : Chart J I
  A : Chart J O
  B : Chart J O

attribute [instance] Sector.finite

def Sector.regular (T : Sector I O) (W : Set ℝ) :=
  T.D.regular W ∧ T.A.regular W ∧ T.B.regular W

structure Active (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (T : Sector I O) (s h r t : ℝ) : Prop where
  common : ∀ i,
    Piece X Y (T.D.up i t) (T.A.up i t) (T.B.up i t) ∧
    Piece X Y (T.D.down i t) (T.A.down i t) (T.B.down i t)
  cap : (r+r+r) • (1 : Matrix I I ℂ) ≤ 1 - ∑ i, (T.D.up i t + T.D.down i t)
  left : RowAt T.m T.A U V s h t
  right : RowAt T.m T.B V V (s-1) h t

variable {J : K → Type} [∀ i, Fintype (J i)] {W : K → Set ℝ} {ρ : PartitionOfUnity K ℝ segment}

def merge (ρ : PartitionOfUnity K ℝ segment) (A : ∀ i, Chart (J i) O) :
    Chart (Σ i, J i) O :=
  ⟨fun z t => ρ z.1 t • (A z.1).up z.2 t,fun z t => ρ z.1 t • (A z.1).down z.2 t⟩

def combine (ρ : PartitionOfUnity K ℝ segment) (T : K → Sector I O) : Sector I O :=
  ⟨Σ i, (T i).J,fun z => (T z.1).m z.2,merge ρ (fun i => (T i).D),
    merge ρ (fun i => (T i).A),merge ρ (fun i => (T i).B)⟩

omit [Fintype O] [DecidableEq O] [Fintype K] [∀ i, Fintype (J i)] in
theorem smooth_merge (o : ∀ i, IsOpen (W i)) (sub : ρ.IsSubordinate W)
    {A : ∀ i, Chart (J i) O} (u : ∀ i, (A i).regular (W i)) : (merge ρ A).smooth := by
  intro z
  exact ⟨ρ.continuous_smul fun t ht => (u z.1 z.2).1.continuousAt
    ((o z.1).mem_nhds (sub z.1 ht)),ρ.continuous_smul fun t ht =>
      (u z.1 z.2).2.continuousAt ((o z.1).mem_nhds (sub z.1 ht))⟩

omit [Fintype K] in
theorem in_domain (sub : ρ.IsSubordinate W) {i : K} {t : ℝ} (h : ρ i t ≠ 0) :
    t ∈ W i := sub i (subset_tsupport _ h)

theorem partition_sum (ρ : PartitionOfUnity K ℝ segment) {t : ℝ} (g : t ∈ segment) :
    ∑ i, ρ i t = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one g

end FlagSplice
