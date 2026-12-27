import ScaleCriterion

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon RowCompare
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000
variable {L : Type} {X Y : States L}

variable {T : Type}

def selectInput (e : T → L) (P : Input L) : Input T :=
  ⟨{ D := P.val.D, val := fun t => P.val.val (e t), hp := fun t => P.val.hp (e t) }, P.property⟩

def select (e : T → L) (A : States L) : States T :=
  ⟨selectInput e A.val,fun i => A.property (e i)⟩

theorem select_prior (e : T → L) {U V : Input L} (h : prior U V) :
    prior (selectInput e U) (selectInput e V) := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,fun i => hF (e i)⟩

def selectSystem (e : T → L) : System L → System T :=
  Quotient.lift (fun U => state (selectInput e U))
    (fun _ _ h => Quotient.sound ⟨select_prior e h.1,select_prior e h.2⟩)

theorem select_sum (e : T → L) (A B : System L) :
    selectSystem e (A+B) = selectSystem e A + selectSystem e B := by
  refine Quotient.inductionOn₂ A B fun P Q => ?_
  rfl

theorem select_prod (e : T → L) (A B : System L) :
    selectSystem e (A*B) = selectSystem e A * selectSystem e B := by
  refine Quotient.inductionOn₂ A B fun P Q => ?_
  rfl

theorem stable_pull (e : T → L) {f : States T → ℝ} (h : Stable (select e X) f) :
    Stable X (fun A => f (select e A)) := by
  refine ⟨h.unit,fun _ => h.pos _,fun A B g => h.mono _ _ (select_prior e g),
    fun A B => h.prod (select e A) (select e B),?_⟩
  intro A B U V C D p q
  have a := congrArg (selectSystem e) p
  have b := congrArg (selectSystem e) q
  rw [select_sum,select_prod] at a b
  exact h.bound (select e A) (select e B) (select e U) (select e V) _ _ a b

def Respects (X Y : States L) : Prop :=
  ∀ i j, X.val.val.val i = X.val.val.val j → Y.val.val.val i = Y.val.val.val j

theorem respect_of_block {m n : ℕ} (hm : 0 < m)
    (b : plainBlocks X.val.val.val Y.val.val.val n m) : Respects X Y :=
  fun _ _ => plain_identical (states_valid X) (states_valid Y) hm b

theorem select_ratios (h : Respects X Y) (e : T → L)
    (he : ∀ i, ∃ t, X.val.val.val (e t) = X.val.val.val i) :
    ratios X Y = ratios (select e X) (select e Y) := by
  ext s
  constructor
  · rintro ⟨n,m,p,⟨F,g⟩,rfl⟩
    exact ⟨n,m,p,⟨F,fun t => g (e t)⟩,rfl⟩
  · rintro ⟨n,m,p,⟨F,g⟩,rfl⟩
    refine ⟨n,m,p,⟨F,?_⟩,rfl⟩
    intro i
    obtain ⟨t,q⟩ := he i
    have ex := congrArg (fun a => tensorPowerMat a n) q
    have ey := congrArg (fun a => tensorPowerMat a m) (h _ _ q)
    exact (congrArg F.apply ex.symm).trans ((g t).trans ey)

theorem upper_iff_finite [Fintype L] (h : Respects X Y) {r : ℝ} :
    r ∈ upperBounds (ratios X Y) ↔ ∃ f : States L → ℝ, Stable X f ∧ 1 ≤ r * f Y := by
  classical
  refine ⟨fun u => ?_,fun ⟨_,hf,p⟩ => hf.upper p⟩
  let e : Set.range X.val.val.val → L := fun t => Classical.choose t.property
  have he (t : Set.range X.val.val.val) : X.val.val.val (e t) = t.val :=
    Classical.choose_spec t.property
  have hi : Function.Injective (select e X).val.val.val :=
    fun i j h => Subtype.ext ((he i).symm.trans (h.trans (he j)))
  rw [select_ratios h e (fun i => ⟨⟨_,i,rfl⟩,he _⟩)] at u
  obtain ⟨f,g,p⟩ := stable_witness hi u
  exact ⟨_,stable_pull e g,p⟩

end PacketSystems
