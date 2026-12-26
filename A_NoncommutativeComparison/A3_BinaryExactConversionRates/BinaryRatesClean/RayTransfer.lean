import FiberLimit
import ReflectedValue

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable {X Y : Packet L} {c : L → ℝ} {g : Packet L → ℝ}
variable {N M : I → ∀ W : Packet L, Sq W.D}

variable [Fintype L]

def RayTest (c : L → ℝ) (g : Packet L → ℝ) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D →
    ∃ x : X.D → ℂ, star x ⬝ᵥ x = 1 ∧
      AllDegrees c (reverseInput X Y).val (rayPoint X Y x)
        (symRadius c g X / symRadius c g Y)

def sectionValue (N : I → ∀ W : Packet L, Sq W.D) (W : Packet L)
    (x : W.D → ℂ) (i : I) : ℝ := log (inverseForm (N i W) x)

structure SectionLaw (c : L → ℝ) (p : I → L → ℝ) (N : I → ∀ W : Packet L, Sq W.D) : Prop where
  valid : ∀ i, Compatible (N i)
  has : ∃ i, p i = degreePart c
  mix : ∀ (W : Packet L) (x : W.D → ℂ), star x ⬝ᵥ x = 1 →
    Mixes p (sectionValue N W x)
  adjust : ∀ (W : Packet L) (x : W.D → ℂ), star x ⬝ᵥ x = 1 →
    Adjusts p (sectionValue N W x) (degreePart c)
  peak : ∀ (W : Packet L) (x : W.D → ℂ), star x ⬝ᵥ x = 1 →
    PeakSection W.val x p (sectionValue N W x)

theorem pure_of_ray (r : Ordinary c g) (b : RayTest c g) (s : SectionLaw c p N)
    (m : ∀ i, Compatible (M i)) (e : ∀ i, Reflects (N i) (M i)) :
    PureTest c g (fun i : {i // p i = degreePart c} => M i.val) := by
  intro X Y hx hy
  obtain ⟨x,u,v⟩ := b X Y hx hy
  have a := div_pos ((ordinary_top r).pos X hx) ((ordinary_top r).pos Y hy)
  have t := ray_unit (Y := Y) u
  have z := fiber_limit r.nonneg r.degree (reverseInput X Y).hp a v
    (ray_positive u s.valid) s.has (s.mix _ _ t) (s.adjust _ _ t) (s.peak _ _ t)
  refine ⟨x,?_⟩
  have eq : (fun i : {i // p i = degreePart c} => rayValue N X Y x i.val) =
      (fun i : {i // p i = degreePart c} => pureValue (M i.val X) (M i.val Y) x) :=
    funext fun i => ray_identity (m i.val) (e i.val) X Y x
  rw [eq] at z
  obtain ⟨y,l,w⟩ := z
  exact ⟨y,u,l,w⟩

end CircleLimits
#print axioms CircleLimits.RayTest
#print axioms CircleLimits.sectionValue
#print axioms CircleLimits.SectionLaw
#print axioms CircleLimits.pure_of_ray
