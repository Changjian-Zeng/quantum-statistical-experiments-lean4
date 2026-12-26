import SpectralStrict

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
open scoped ENNReal Classical
set_option maxHeartbeats 1600000
variable {T : Type}

def domain (X : Table T) : Set (Table T) := {Z | ordered X Z ∧ shared Z}

/-- Tests of normalized finite tables. Monotonicity concerns a single stochastic map. -/
structure Normalized (X : Table T) (f : Table T → ℝ) : Prop where
  unit : f X = 1
  pos : ∀ Z ∈ domain X, 0 ≤ f Z
  mono : ∀ Z ∈ domain X, ∀ W ∈ domain X, kernel W.row Z.row → f Z ≤ f W
  add : ∀ Z ∈ domain X, ∀ W ∈ domain X, f (tensor Z W) = f Z + f W

def values (X Y : Table T) : Set ℝ :=
  {a | Y ∈ domain X ∧ ∃ f : Table T → ℝ, Normalized X f ∧ f Y = a}

def testRate (X Y : Table T) : ℝ≥0∞ :=
  if Y ∈ domain X then (sSup (ENNReal.ofReal '' values X Y))⁻¹ else 0

variable [Fintype T] {X : Table T} (hx : shared X)
include hx

theorem domain_iff {Z : Table T} : Z ∈ domain X ↔ point Z ∈ cone (point X) :=
  (shared_iff hx).symm

theorem domain_zero : vac T ∈ domain X :=
  (domain_iff hx).mpr (cone (point X)).zero_mem

theorem domain_origin : X ∈ domain X := (domain_iff hx).mpr (origin (point X)).property

theorem domain_tensor {Z W : Table T} (hz : Z ∈ domain X) (hw : W ∈ domain X) :
    tensor Z W ∈ domain X :=
  (domain_iff hx).mpr ((cone (point X)).add_mem
    ((domain_iff hx).mp hz) ((domain_iff hx).mp hw))

theorem domain_word {Z : Table T} (hz : Z ∈ domain X) (n : ℕ) : word Z n ∈ domain X := by
  rw [domain_iff hx,point_word]
  exact (cone (point X)).nsmul_mem ((domain_iff hx).mp hz) n

theorem normalized_word {f : Table T → ℝ} (hf : Normalized X f) {Z : Table T}
    (hz : Z ∈ domain X) (n : ℕ) : f (word Z n) = n * f Z := by
  have eq {Y W : Table T} (hy : Y ∈ domain X) (hw : W ∈ domain X)
      (e : point Y = point W) : f Y = f W :=
    le_antisymm (hf.mono Y hy W hw e.le) (hf.mono W hw Y hy e.ge)
  induction n with
  | zero =>
    have a := domain_word hx hz 0
    have e := eq a (domain_tensor hx a a) (by rw [point_word,zero_smul,← point_add,
      point_word,zero_smul,add_zero])
    rw [hf.add _ a _ a] at e
    rw [Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    have a := domain_word hx hz n
    rw [eq (domain_word hx hz (n+1)) (domain_tensor hx a hz)
      (by rw [point_word,succ_nsmul,← point_add,point_word]),hf.add _ a _ hz,ih]
    push_cast
    ring

theorem value_le {Y : Table T} (hy : Y ∈ domain X) {a : ℝ} (ha : a ∈ values X Y) :
    a ≤ height (origin (point X)) ⟨point Y,(domain_iff hx).mp hy⟩ := by
  obtain ⟨_,f,hf,rfl⟩ := ha
  refine le_csInf (scale_nonempty (dominates _) _) ?_
  rintro _ ⟨n,m,hn,e,rfl⟩
  change n • point Y ≤ m • point X at e
  rw [← point_word,← point_word] at e
  have h := hf.mono _ (domain_word hx hy n) _ (domain_word hx (domain_origin hx) m) e
  rw [normalized_word hx hf hy,normalized_word hx hf (domain_origin hx),hf.unit,mul_one] at h
  rwa [le_div_iff₀ (by positivity),mul_comm]

end ListSpectrum

#print axioms ListSpectrum.domain
#print axioms ListSpectrum.Normalized
#print axioms ListSpectrum.values
#print axioms ListSpectrum.testRate
#print axioms ListSpectrum.domain_iff
#print axioms ListSpectrum.domain_zero
#print axioms ListSpectrum.domain_origin
#print axioms ListSpectrum.domain_tensor
#print axioms ListSpectrum.domain_word
#print axioms ListSpectrum.normalized_word
#print axioms ListSpectrum.value_le
