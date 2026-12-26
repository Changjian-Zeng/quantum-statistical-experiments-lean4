import MeetNegative

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid SlopeForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G E L : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype E] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {K : E → Matrix G I ℂ}

abbrev sampleKraus (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (K : E → Matrix G I ℂ) (a : L → Fin 2) (s : L → ℝ) :
    E → Matrix (sample v hy a s).D (sample u hz a s).D ℂ := meetKraus u v K

theorem sample_root (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) (t : ℝ) :
    u.form i t = CFC.sqrt (u.form i t) ^ 2 := by
  rw [sq, CFC.sqrt_mul_sqrt_self _ (u.form_pos hz i t)]

theorem sample_push (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (a : L → Fin 2) (s : L → ℝ) (l : L)
    (h : 0 < s l) (g : s l < 1) (k : E) :
    sampleKraus u v hz hy K a s k * ((sample u hz a s).val l ^ 2)⁻¹ *
      (sampleKraus u v hz hy K a s k)ᴴ ≤
      ((sample v hy a s).val l ^ 2)⁻¹ := by
  have r := meet_inverse u v hz hy hk hb (a l) k h g
  rw [sample_root u hz, sample_root v hy] at r
  exact r

theorem sample_back (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (a : L → Fin 2) (s : L → ℝ) (l : L)
    (h : s l < 0) (g : -1 < s l) :
    (sample u hz a s).val l ^ 2 ≤ (Fintype.card E : ℝ) •
      ∑ k, (sampleKraus u v hz hy K a s k)ᴴ * ((sample v hy a s).val l ^ 2) *
        sampleKraus u v hz hy K a s k := by
  have r := meet_negative u v hz hy hk hb (a l) (neg_pos.mpr h) (neg_lt.mp g)
  rw [neg_neg, sample_root u hz, sample_root v hy] at r
  exact r

end ArcOrder
#print axioms ArcOrder.sampleKraus
#print axioms ArcOrder.sample_root
#print axioms ArcOrder.sample_push
#print axioms ArcOrder.sample_back
