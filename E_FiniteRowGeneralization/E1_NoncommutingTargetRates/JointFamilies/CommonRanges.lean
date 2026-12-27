import BlockCriteria
import NearTransfer
import SupportFrame

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def SameRange (X : ι → Sq I) : Prop :=
  ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin

theorem faithful_same_range {X : ι → Sq I} (hx : ∀ i, IsFaithfulState (X i)) :
    SameRange X := by
  have h (i : ι) : LinearMap.range (X i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hx i).1.isUnit)
  exact fun i j => (h i).trans (h j).symm

theorem reset_transport {X : ι → Sq I} {Y : ι → Sq J} (h : Exact X Y) (j : ι) (t : ℝ) :
    Exact (resetRows X j t) (resetRows Y j t) := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F,fun i => ?_⟩
  change F.toLinearMap ((t:ℂ) • X i + ((1-t:ℝ):ℂ) • X j) = _
  rw [map_add,map_smul,map_smul]
  change t • F.apply (X i) + (1-t) • F.apply (X j) = _
  rw [hF,hF]
  rfl

variable {h a b c d : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}
    {A : Fin h → Sq (Fin c)} {B : Fin h → Sq (Fin d)}

def CommonReturn (X : Fin h → Sq (Fin a)) (Y : Fin h → Sq (Fin b)) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : Fin h → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ SameRange K ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

theorem common_return_iff (j : Fin h) : CommonReturn X Y ↔ FaithfulReturn X Y := by
  let : Nonempty (Fin h) := ⟨j⟩
  constructor
  · rintro ⟨G,f,d,K,hk,s,e⟩
    obtain ⟨k,D,hd,kd,dk,hp,_⟩ := row_support_dimension hk s
    exact ⟨k,D,⟨hp,hd⟩,(row_auxiliary_iff X Y kd dk).mp e⟩
  · rintro ⟨k,D,hd,e⟩
    exact ⟨Fin k,inferInstance,inferInstance,D,fun i => (hd.2 i).isQuantumState,
      faithful_same_range hd.2,e⟩

theorem common_return_push (g : Exact A X) (f : Exact Y B)
    (hr : CommonReturn X Y) : CommonReturn A B := by
  obtain ⟨G,i,d,K,hk,s,e⟩ := hr
  exact ⟨G,i,d,K,hk,s,exact_trans (exact_kron g (exact_id K))
    (exact_trans e (exact_kron f (exact_id K)))⟩

theorem near_push {P : (Fin h → Sq (Fin b)) → Prop} {Q : (Fin h → Sq (Fin d)) → Prop}
    (p : ∀ i, IsQuantumState (Y i)) (q : ∀ i, IsQuantumState (B i))
    (g : Exact Y B) (j : Fin h) (f : ∀ {Z W}, Exact Z W → P Z → Q W)
    (hn : NearbyBlocks Y j P) : NearbyBlocks B j Q := by
  intro ε hε
  obtain ⟨Z,⟨hz,hj,hp⟩,r⟩ := hn ε hε
  have ht : NearTarget Y p j ε P := by
    refine ⟨Z,hz,hj,fun i => ?_,hp⟩
    rw [← halfTrace_sub]
    exact r i
  obtain ⟨W,hw,ho,he,hq⟩ := row_near_transfer (hb := q) g f ht
  refine ⟨W,⟨hw,ho,hq⟩,fun i => ?_⟩
  rw [halfTrace_sub (hw i).1.1 (q i).1.1]
  exact he i

theorem equal_push (g : Exact A X) (f : Exact Y B)
    (hr : EqualBlocks X Y) : EqualBlocks A B :=
  hr.mono fun _ h => mean_plain_transport g h f

theorem common_range_criterion (hx : ∀ i, IsQuantumState (X i)) (sx : SameRange X)
    (hy : ∀ i, IsQuantumState (Y i)) (sy : SameRange Y) (j : Fin h) :
    (AtLeastOne X Y ↔ ∀ t ∈ Set.Ioo (0:ℝ) 1, StrictGain X (resetRows Y j t)) ∧
    (AtLeastOne X Y ↔ NearbyBlocks Y j (EqualBlocks X)) ∧
    (AtLeastOne X Y ↔ NearbyBlocks Y j (CommonReturn X)) ∧
    (AtLeastOne X Y ↔ NearbyBlocks Y j (fun Z => EqualBlocks X Z ∧ CommonReturn X Z)) := by
  let : Nonempty (Fin h) := ⟨j⟩
  obtain ⟨c,A,ha,xa,ax,pc,_⟩ := row_support_dimension hx sx
  obtain ⟨d,B,hb,yb,back,pd,_⟩ := row_support_dimension hy sy
  obtain ⟨reset,equal,aux,both⟩ := common_target_criterion pc pd ha hb j
  have r : AtLeastOne X Y ↔ AtLeastOne A B := row_plain_threshold xa ax yb back 1
  have qb i := (hb i).isQuantumState
  have all (p : AtLeastOne X Y) : NearbyBlocks Y j (fun Z => EqualBlocks X Z ∧ CommonReturn X Z) :=
    near_push qb hy back j
      (fun {_ _} f g => ⟨equal_push xa f g.1,
        common_return_push xa f ((common_return_iff j).mpr g.2)⟩) (both.mp (r.mp p))
  have l (p : NearbyBlocks Y j (EqualBlocks X)) : AtLeastOne X Y :=
    r.mpr (equal.mpr (near_push hy qb yb j (fun {_ _} f => equal_push ax f) p))
  have v (p : NearbyBlocks Y j (CommonReturn X)) : AtLeastOne X Y :=
    r.mpr (aux.mpr (near_push hy qb yb j
      (fun {_ _} f g => (common_return_iff j).mp (common_return_push ax f g)) p))
  have sub {P Q : (Fin h → Sq (Fin b)) → Prop} (f : ∀ Z, P Z → Q Z)
      (p : NearbyBlocks Y j P) : NearbyBlocks Y j Q := by
    intro ε hε
    obtain ⟨Z,⟨hz,ho,hp⟩,he⟩ := p ε hε
    exact ⟨Z,⟨hz,ho,f Z hp⟩,he⟩
  refine ⟨?_,⟨fun p => sub (fun _ g => g.1) (all p),l⟩,⟨fun p => sub (fun _ g => g.2)
    (all p),v⟩,⟨all,fun p => l (sub (fun _ g => g.1) p)⟩⟩
  rw [r,reset]
  apply forall_congr'
  intro t
  unfold StrictGain
  rw [mean_plain_rebase xa ax (reset_transport yb j t) (reset_transport back j t)]

theorem common_range_bounds (hx : ∀ i, IsQuantumState (X i)) (sx : SameRange X)
    (hy : ∀ i, IsQuantumState (Y i)) (sy : SameRange Y) (j : Fin h) :
    (StrictGain X Y → EqualBlocks X Y ∧ CommonReturn X Y) ∧
    (EqualBlocks X Y ∨ CommonReturn X Y → AtLeastOne X Y) := by
  let : Nonempty (Fin h) := ⟨j⟩
  obtain ⟨c,A,ha,xa,ax,pc,_⟩ := row_support_dimension hx sx
  obtain ⟨d,B,hb,yb,back,pd,_⟩ := row_support_dimension hy sy
  obtain ⟨upper,lower⟩ := original_block_bounds pc pd ha hb
  constructor
  · intro p
    unfold StrictGain at p
    rw [mean_plain_rebase xa ax yb back] at p
    obtain ⟨q,w⟩ := upper p
    exact ⟨equal_push xa back q,common_return_push xa back ((common_return_iff j).mpr w)⟩
  · intro p
    apply (row_plain_threshold xa ax yb back 1).mpr
    exact lower (p.imp (equal_push ax yb)
      (fun g => (common_return_iff j).mp (common_return_push ax yb g)))

end QuantumCommon
