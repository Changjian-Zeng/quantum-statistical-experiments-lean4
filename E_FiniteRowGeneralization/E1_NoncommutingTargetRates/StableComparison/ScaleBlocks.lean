import PacketSeparation
import PacketStates
import AnchoredRows

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon RowCompare
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000
variable {L : Type} {X Y : States L}

def ratios (X Y : States L) := blockSlopes (plainBlocks X.val.val.val Y.val.val.val)

theorem power_order_iff (X Y : States L) (n m : ℕ) :
    reaches (mass Y ^ m) (mass X ^ n) ↔ plainBlocks X.val.val.val Y.val.val.val n m := by
  rw [← mass_many,← mass_many]
  exact (reaches_state (many Y m).val (many X n).val)

theorem Stable.block {f : States L → ℝ} (hf : Stable X f) {n m : ℕ}
    (p : plainBlocks X.val.val.val Y.val.val.val n m) : (m:ℝ) * f Y ≤ n := by
  have h := hf.mono (many Y m) (many X n) p
  rwa [hf.many_value,hf.many_value,hf.unit,mul_one] at h

theorem scale_read [Fintype L] (hi : Function.Injective X.val.val.val)
    (s : Scale reaches (mass X)) :
    Stable X (fun Y => s.g.val (s.lift (mass Y) (mass_floor Y) (mass_cover X hi Y))) := by
  let w (Y : States L) := s.lift (mass Y) (mass_floor Y) (mass_cover X hi Y)
  change Stable X (fun Y => s.g.val (w Y))
  constructor
  · have e : w X = sample s.d := sector_eq s.origin.symm
    exact (congrArg s.g.val e).trans s.g.property.2.1
  · exact fun Y => s.g.property.1.pos (w Y)
  · exact fun A B h => sector_mono s.g (a := w A) (b := w B) (s.ext _ _ h)
  · intro A B
    have e : w (pair A B) = combine (w A) (w B) := sector_eq rfl
    exact (congrArg s.g.val e).trans (sector_add s.g _ _)
  · intro A B U V C D h k
    exact mix_mono s.g (w A) (w B) (w U) (w V) (c := C) (d := D) h k

theorem cancel_repeat {M : Type*} [Products M] {R : M → M → Prop}
    (l : RowCompare.Compatible R) {u v d : M} (h : R (v*d) (u*d)) (t : ℕ) :
    R (v^t*d) (u^t*d) := by
  induction t with
  | zero => simpa using l.refl d
  | succ t ih =>
    have a := l.mul h (v^t)
    have b := l.mul ih u
    rw [pow_succ',pow_succ]
    rw [mul_right_comm v d,mul_right_comm u d,mul_comm u] at a
    rw [mul_right_comm (v^t) d,mul_right_comm (u^t) d] at b
    exact l.trans a b

theorem catalyst_blocks [Fintype L] (hi : Function.Injective X.val.val.val) {n m : ℕ}
    (h : cancel reaches (mass Y ^ m) (mass X ^ n)) :
    ∃ k : ℕ, 0 < k ∧ ∀ t : ℕ, plainBlocks X.val.val.val Y.val.val.val (n*t+k) (m*t) := by
  rw [← mass_many,← mass_many] at h
  obtain ⟨G,z,d,ne,K,hk,e⟩ := cancel_faithful (P := (many X n).val) (Q := (many Y m).val) h
  let P : Packet L := { D := G, val := K, hp := fun i => (hk i).1 }
  let A : States L := ⟨⟨P,ne⟩,fun i => (hk i).2⟩
  have q : reaches (mass (many Y m)*mass A) (mass (many X n)*mass A) := e
  rw [mass_many,mass_many] at q
  obtain ⟨k,hk',prep⟩ := faithful_preparation (states_valid X) hk (fun _ _ he => congrArg _ (hi he))
  have c : reaches (mass A) (mass (many X k)) := prep
  rw [mass_many] at c
  refine ⟨k,hk',fun t => (power_order_iff X Y _ _).mp ?_⟩
  have l := reaches_law L
  have a := l.mul (mass_floor A) (mass Y ^ (m*t))
  have b := cancel_repeat l q t
  have g := l.mul c (mass X ^ (n*t))
  rw [one_mul,mul_comm (mass A)] at a
  rw [← pow_mul,← pow_mul] at b
  rw [mul_comm (mass A),mul_comm (mass X ^ k),← pow_add] at g
  exact l.trans (l.trans a b) g
end PacketSystems
