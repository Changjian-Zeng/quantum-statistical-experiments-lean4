import TangentComparison
import SubstateOutput

noncomputable section
namespace TraceHull
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms OrderFamily PacketSystems
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {L J : Type} [Fintype L] [Fintype J] {b : L} {D : Packet L → ℝ}

structure Direction (g : States L → ℝ) : Prop where
  tensor : ∀ X Y, g (pair X Y) = g X + g Y
  power : ∀ X n, g (many X n) = n * g X
  nonneg : ∀ X, 0 ≤ g X

omit [Fintype L] in
theorem combine (W : J → States L) (a : J → ℕ) :
    ∃ X : States L, ∀ g : States L → ℝ, Direction g → g X = ∑ i, (a i:ℝ)*g (W i) := by
  classical
  suffices h : ∀ s : Finset J, ∃ X : States L, ∀ g : States L → ℝ, Direction g →
      g X = ∑ i ∈ s, (a i:ℝ)*g (W i) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨many (pureUnit L) 0,fun g u => ?_⟩
    rw [u.power,Nat.cast_zero,zero_mul,Finset.sum_empty]
  | @insert i s hi ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨pair (many (W i) (a i)) B,fun g u => ?_⟩
    rw [u.tensor,u.power,h _ u,Finset.sum_insert hi]

structure Direct (L : Type) [Fintype L] where
  c : L → ℝ
  p : ∀ i, 0 ≤ c i
  e : ∑ i, c i = 1
  s : ArcFamily.Partition c

def Direct.read (a : Direct L) (X : States L) : ℝ := -log (ArcFamily.value a.s X.val.val)

theorem Direct.direction (a : Direct L) : Direction a.read := by
  have h := ArcFamily.value_physical a.s a.p a.e
  have p (X : States L) := h.pos X.val.val X.val.property
  have k : OrderFamily.Reading a.c (ArcFamily.value a.s) :=
    ⟨CongruentForms.value_nonneg h.ordinary,h.pos,h.mul,h.scalar⟩
  constructor
  · intro X Y
    change -log (ArcFamily.value a.s (X.val.val.prod Y.val.val)) = _
    rw [h.mul,log_mul (p X).ne' (p Y).ne',neg_add]
    rfl
  · intro X n
    change -log (ArcFamily.value a.s (X.val.val.tensor n)) = _
    rw [k.tensor (.inl h.channel),log_pow,← mul_neg]
    rfl
  · intro X
    have g := h.channel X.val.val (Packet.one L)
      ((reaches_state (atom L) X.val).mp (mass_floor X))
    rw [ArcFamily.value_one] at g
    exact neg_nonneg.mpr (log_nonpos (p X).le g)

omit [Fintype L] in
theorem tangent_direction (r : Tangent b D) : Direction (fun X : States L => D X.val.val) := by
  constructor
  · intro X Y
    change D (X.val.val.prod Y.val.val) = _
    rw [r.mul,rowTrace,rowTrace,X.property,Y.property,Complex.one_re,one_mul,one_mul,add_comm]
  · exact tangent_many r
  intro X
  have h := r.mono X.val.val (many X 0).val.val
    ((reaches_state (many X 0).val X.val).mp
      (show reaches (mass (many X 0)) (mass X) from by rw [mass_many,pow_zero];exact mass_floor X))
  simpa only [tangent_many r,Nat.cast_zero,zero_mul] using h

theorem direct_compare (r : Tangent b D) {X Y : States L} (h : ∀ a : Direct L, a.read Y ≤ a.read X) :
    D Y.val.val ≤ D X.val.val := by
  let : Nonempty L := ⟨b⟩
  apply tangent_substate r
  apply substate_output
  intro c p e s
  simpa only [Direct.read,neg_le_neg_iff,one_mul] using h ⟨c,p,e,s⟩

end TraceHull
