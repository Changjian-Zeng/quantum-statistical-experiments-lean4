import Mathlib

noncomputable section
open Filter Real
namespace PowerMajorization

structure Law (ι : Type) [Fintype ι] where
  val : ι → ℝ
  nonneg : ∀ i, 0 ≤ val i
  total : ∑ i, val i = 1

instance {ι : Type} [Fintype ι] : CoeFun (Law ι) (fun _ => ι → ℝ) := ⟨Law.val⟩

abbrev ProbVec (d : ℕ) := Law (Fin d)

structure BinaryClassicalExp (ι : Type) [Fintype ι] where
  p : Law ι
  q : Law ι

structure Channel (ι κ : Type) [Fintype κ] where
  entry : ι → κ → ℝ
  nonneg : ∀ i j, 0 ≤ entry i j
  rows : ∀ i, ∑ j, entry i j = 1

structure Balanced (ι : Type) [Fintype ι] extends Channel ι ι where
  cols : ∀ j, ∑ i, entry i j = 1

abbrev DoublyStochastic (d : ℕ) := Balanced (Fin d)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

def Sends (K : Channel ι κ) (p : Law ι) (q : Law κ) : Prop :=
  ∀ j, ∑ i, p i * K.entry i j = q j

def Converts (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ) : Prop :=
  ∃ K : Channel ι κ, Sends K Y.p X.p ∧ Sends K Y.q X.q

def Majorizes (x y : Law ι) : Prop :=
  ∃ D : Balanced ι, Sends D.toChannel y x

def DescendingSums (x y : Law ι) : Prop :=
  ∃ a b : Fin (Fintype.card ι) ≃ ι, Antitone (x.val ∘ a) ∧ Antitone (y.val ∘ b) ∧
    ∀ k : ℕ, ∑ i : Fin (Fintype.card ι), (if i.val < k then x (a i) else 0) ≤
      ∑ i : Fin (Fintype.card ι), (if i.val < k then y (b i) else 0)

def tensorPow (x : Law ι) (n : ℕ) : Law (Fin n → ι) where
  val w := ∏ j, x (w j)
  nonneg w := Finset.prod_nonneg fun j _ => x.nonneg (w j)
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ i => x i)]
    simp [x.total]

def copies (Y : BinaryClassicalExp ι) (n : ℕ) : BinaryClassicalExp (Fin n → ι) :=
  ⟨tensorPow Y.p n,tensorPow Y.q n⟩

def uniform (ι : Type) [Fintype ι] [Nonempty ι] : Law ι where
  val _ := (Fintype.card ι : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

def encode [NeZero d] (x : ProbVec d) : BinaryClassicalExp (Fin d) := ⟨uniform _,x⟩

def PowerMajorizationSet (d : ℕ) (y : ProbVec d) : Set (Fin d → ℝ) :=
  {v | ∃ x : ProbVec d, x.val = v ∧ ∃ n : ℕ, 1 ≤ n ∧ Majorizes (tensorPow x n) (tensorPow y n)}

abbrev Atoms := AddMonoidAlgebra ℝ ℝ

def Positive (μ : Atoms) : Prop := ∀ u, 0 ≤ μ.coeff u

def avg (μ : Atoms) (f : ℝ → ℝ) : ℝ := ∑ u ∈ μ.coeff.support, μ.coeff u * f u

def moment (μ : Atoms) (s : ℝ) := avg μ (fun u => exp (s*u))
def slope (μ : Atoms) (s : ℝ) := avg μ (fun u => u * exp (s*u))
def overlap (μ : Atoms) (t : ℝ) := avg μ (fun u => min (exp t) (exp u))
def put (μ : Atoms) (t : ℝ) := avg μ (fun u => max (exp t - exp u) 0)

def atom (p q : ℝ) : Atoms :=
  if 0 < p ∧ 0 < q then AddMonoidAlgebra.single (log (q/p)) p else 0

def law (X : BinaryClassicalExp ι) : Atoms := ∑ i, atom (X.p i) (X.q i)

def flip (X : BinaryClassicalExp ι) : BinaryClassicalExp ι := ⟨X.q,X.p⟩

def Bottom (μ : Atoms) (m : ℝ) : Prop := 0 < μ.coeff m ∧ ∀ u ∈ μ.coeff.support, m ≤ u

def Steps (μ ν : Atoms) (m : ℝ) : AddSubmonoid ℝ :=
  AddSubmonoid.closure {s | 0 < s ∧ m+s ∈ μ.coeff.support ∪ ν.coeff.support}

def LeftTest (μ ν : Atoms) : Prop :=
  moment μ 0 = moment ν 0 → ∀ m : ℝ, Bottom μ m → Bottom ν m → μ.coeff m = ν.coeff m →
    ∀ t : ℝ, put μ t < put ν t →
      ∃ s : ℝ, 0 < s ∧ s ∈ Steps μ ν m ∧ put ν (t-s) < put μ (t-s)

def LowerTable (μ ν : Atoms) : Prop :=
  moment μ 0 ≤ moment ν 0 ∧
  (moment μ 0 = moment ν 0 → slope μ 0 < slope ν 0 ∧ ∀ s : ℝ, s < 0 → moment ν s < moment μ s)

def StrictTable (μ ν : Atoms) : Prop :=
  LowerTable μ ν ∧ (∀ s : ℝ, 0 < s → s < 1 → moment μ s < moment ν s) ∧
  moment μ 1 ≤ moment ν 1 ∧
  (moment μ 1 = moment ν 1 → slope ν 1 < slope μ 1 ∧ ∀ s : ℝ, 1 < s → moment ν s < moment μ s)

def Criterion (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ) : Prop :=
  law Y = 0 ∨ law Y = law X ∨
    (StrictTable (law Y) (law X) ∧ LeftTest (law Y) (law X) ∧ LeftTest (law (flip Y)) (law (flip X)))

def supportCount (x : ProbVec d) := (Finset.univ.filter (fun i => 0 < x i)).card
def powerSum (x : ProbVec d) (s : ℝ) := ∑ i, if 0 < x i then x i ^ s else 0
def entropy (x : ProbVec d) := - ∑ i, x i * log (x i)
def logSum (x : ProbVec d) := ∑ i, log (x i)

def VectorTest [NeZero d] (x y : ProbVec d) : Prop :=
  (∃ σ : Equiv.Perm (Fin d), ∀ i, x i = y (σ i)) ∨
    (supportCount y ≤ supportCount x ∧
    (∀ s : ℝ, 0 < s → s < 1 → powerSum y s < powerSum x s) ∧
    (∀ s : ℝ, 1 < s → powerSum x s < powerSum y s) ∧ entropy y < entropy x ∧
    (supportCount y = supportCount x → logSum y < logSum x ∧
      ∀ s : ℝ, s < 0 → powerSum x s < powerSum y s) ∧
    LeftTest (law (encode y)) (law (encode x)) ∧
    LeftTest (law (flip (encode y))) (law (flip (encode x))))

def WeakTest (x y : ProbVec d) : Prop :=
  (∀ s : ℝ, 0 < s → s < 1 → powerSum y s ≤ powerSum x s) ∧
  (∀ s : ℝ, 1 < s → powerSum x s ≤ powerSum y s) ∧
  ((∀ i, 0 < y i) → (∀ i, 0 < x i) ∧ ∀ s : ℝ, s < 0 → powerSum x s ≤ powerSum y s)

def BinaryOrderStatement : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (Y : BinaryClassicalExp α) (X : BinaryClassicalExp β),
    ((∃ n : ℕ, 1 ≤ n ∧ Converts (copies Y n) (copies X n)) ↔ Criterion Y X) ∧
    ((∀ᶠ n : ℕ in atTop, Converts (copies Y n) (copies X n)) ↔ Criterion Y X)

def MembershipStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] (x y : ProbVec d), (x.val ∈ PowerMajorizationSet d y ↔ VectorTest x y) ∧
    ((∀ᶠ n : ℕ in atTop, Majorizes (tensorPow x n) (tensorPow y n)) ↔ VectorTest x y)

def ConvexityStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] (y : ProbVec d), Convex ℝ (PowerMajorizationSet d y)

def ClosureStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] (x y : ProbVec d), x.val ∈ closure (PowerMajorizationSet d y) ↔ WeakTest x y

end PowerMajorization