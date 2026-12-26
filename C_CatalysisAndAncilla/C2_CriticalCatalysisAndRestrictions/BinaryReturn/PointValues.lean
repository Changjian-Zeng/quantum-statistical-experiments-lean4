import FlagOrder

noncomputable section
namespace FlagDecision
open Matrix FlagAngles FlagOrder
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {E D : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]

def atom (x : Point) : E →ₗ[ℝ] ((Point → ℝ) → E) where
  toFun v := fun g => g x • v
  map_add' u v := by funext g; simp [smul_add]
  map_smul' a v := by funext g; simp [smul_comm (g x) a]

theorem representation (f : Point → E →ₗ[ℝ] D) :
    ∃ L : ((Point → ℝ) → E) →ₗ[ℝ] D, ∀ z v, L (atom z v) = f z v := by
  classical
  let T := Finsupp.lsum ℝ (atom (E:=E))
  have coord (z : Point) (x : Point →₀ E) : T x (fun t => if t = z then 1 else 0) = x z := by
    simp only [T,Finsupp.lsum_apply,Finsupp.sum,Finset.sum_apply,atom,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ e
      simp [e]
    · intro e
      simp [Finsupp.notMem_support_iff.mp e]
  have inj : Function.Injective T := by
    intro a b h
    ext z
    rw [← coord z,← coord z,h]
  obtain ⟨L,q⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨(Finsupp.lsum ℝ f).comp L,fun z v => ?_⟩
  have e : L (T (Finsupp.single z v)) = Finsupp.single z v := LinearMap.congr_fun q _
  rw [show T (Finsupp.single z v) = atom z v from Finsupp.lsum_single ℝ atom z v] at e
  rw [LinearMap.comp_apply,e,Finsupp.lsum_single]

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

abbrev Scores (O D : Type) [AddCommGroup D] [Module ℝ D] :=
  Point → Matrix (Bool × O) (Bool × O) ℂ →ₗ[ℝ] D

def difference (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (F G : Scores O D)
    (t : Trial I O) :=
  (∑ r, (F (t.dest r) (t.K r * input X Point.u t.start * (t.K r)ᴴ) +
    t.start.ratio • G (t.dest r) (t.K r * input Y Point.v t.start * (t.K r)ᴴ))) -
    (F t.start (output U Point.u t.start) + t.start.ratio • G t.start (output V Point.v t.start))

def PointTest (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∀ (D : Type) [AddCommGroup D] [Module ℝ D] (Q : Set D), Complete Q →
    ∀ F G : Scores O D, ∃ t : Trial I O, Small t ∧ difference X Y U V F G t ∉ Q

theorem single_at (w : Point → ℝ) (u : Point → Bool → ℂ) (X : Matrix I I ℂ)
    (t : Trial I O) (r : t.R) :
    FlagOrder.single w u X t r =
      (fun g : Point → ℝ => w t.start • g (t.dest r) • (t.K r * input X u t.start * (t.K r)ᴴ)) := rfl

theorem point_iff : Criterion X Y U V ↔ PointTest X Y U V := by
  constructor
  · intro h D g m Q q F G
    obtain ⟨L,l⟩ := representation F
    obtain ⟨R,r⟩ := representation G
    obtain ⟨t,b,n⟩ := compare_iff.mp h D Q q.1 (L.coprod R)
    refine ⟨t,b,?_⟩
    have mx (z : Point) (A : Matrix (Bool × O) (Bool × O) ℂ) :
        L (fun g : Point → ℝ => g z • A) = F z A := l z A
    have my (a : ℝ) (z : Point) (A : Matrix (Bool × O) (Bool × O) ℂ) :
        R (fun g : Point → ℝ => a • g z • A) = a • G z A :=
      (map_smul R a (atom z A)).trans (congrArg (a • ·) (r z A))
    simpa only [difference,LinearMap.coprod_apply,branch,single_at,rest,one_smul,mx,my] using n
  intro h Q q
  let F : Scores O (Values O) := fun z => (LinearMap.inl ℝ (Both O) (Both O)).comp (atom z)
  let G : Scores O (Values O) := fun z => (LinearMap.inr ℝ (Both O) (Both O)).comp (atom z)
  obtain ⟨t,b,n⟩ := h (Values O) Q q F G
  refine ⟨t,b,?_⟩
  rw [FlagOrder.expand]
  simpa [F,G,difference,branch,rest,single_at,atom,Pi.smul_def] using n

end FlagDecision