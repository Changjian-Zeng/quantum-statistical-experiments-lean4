import QuantumCommon.JdJoint
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

theorem jdRead_post (e : JdRead Z Y R) (h : Exact Y W) : JdRead Z W R := by
  obtain ⟨p,hp⟩ := e
  obtain ⟨T,hT⟩ := mean_push_channel (fcLeft V U) fcLeft_iso
  obtain ⟨F,hF⟩ := mean_push_channel (fcRight V U) fcRight_iso
  obtain ⟨S,hS⟩ := exact_trans h (show Exact W (fun j => fcLeft V U * W j *
    (fcLeft V U)ᴴ) from ⟨T,fun j => hT _⟩)
  obtain ⟨D,hD⟩ := fcJoin S F
  refine ⟨p,exact_trans hp ⟨D,fun j => ?_⟩⟩
  rw [hD,jdAct_left,jdAct_right,S.apply_smul,F.apply_smul,hS,hF]
  simp only [jdAct_split,Matrix.mul_smul,Matrix.smul_mul]

def JdCompressed (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G)
    (z : Fin 2 → U → ℂ) (n b : ℕ) (L : ℝ) : Prop :=
  ∃ (E D : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Fintype D) (_ : DecidableEq D)
    (X : Fin 2 → Sq E) (B S : Fin 2 → Sq D),
    (∀ i, IsQuantumState (X i)) ∧ (∀ i, IsQuantumState (B i)) ∧
    Exact (fcBlock Z n) X ∧ Exact B (fcBlock Y b) ∧
    JdGramInput X S z ∧ ∀ i, LoewnerLE (S i) ((L : ℂ) • B i)

theorem jdCompressed_read [Nonempty U] {z : Fin 2 → U → ℂ} {a L : ℝ} {b j : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (hL : 0 ≤ L) (hc : JdCompressed Z Y z n b L)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hj : log (1+L)/a ≤ (j:ℝ)) :
    JdRead (fcBlock Z (n+j)) (fcBlock Y b) (fun i => vecProj (z i)) := by
  obtain ⟨E,D,_,_,_,_,X,B,S,hX,hB,hpre,hpost,hg,hS⟩ := hc
  have ht := exact_trans hpre (jdGram_block hX hz hg)
  obtain ⟨q,_,hq⟩ := jdRepair hx hB (fun i => jdGram_ray_state (hz i))
    hL hS ht ha.le h (jdRepair_threshold hL ha hj)
  exact jdRead_post ⟨q,hq⟩ hpost


theorem jdCompressed_rate [Nonempty U] {z : Fin 2 → U → ℂ} {a L r : ℝ} {b j v : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (hL : 0 ≤ L) (hc : JdCompressed Z Y z n b L)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hj : log (1+L)/a ≤ (j:ℝ)) (hv : v ≤ b)
    (hs : JdSupply Z (fun i => vecProj (z i)) Y (n+j) v)
    (hn : 0 < n+j) (hr : 0 ≤ r) (hg : r*↑(n+j) < v) :
    EventuallyFloor (plainBlocks Z Y) r := by
  have hd := jdCompressed_read hx hz hL hc ha h hj
  exact jdSupply_rate hx hy (fun i => jdGram_ray_state (hz i))
    (jdRead_post hd (discard_power Y (fun i => (hy i).2) hv)) hs hn hr hg

end QuantumCommon
