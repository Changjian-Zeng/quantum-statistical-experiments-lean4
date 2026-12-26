import QuantumCommon.AtMatch

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
set_option maxHeartbeats 1700000

variable {H G F : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] {V : Fin 2 → Sq H} {Y : Fin 2 → Sq G}
    {T : Fin 2 → Sq F} {a b n p v L : ℕ}

/-- Keep the witnesses and all tag allowances fixed when appending an output channel. -/
theorem JdTagged.post (h : JdTagged V Y) (e : Exact Y T) : JdTagged V T := by
  obtain ⟨I,O,D,_,_,_,_,_,_,_,A,q,r,B,U,hpre,hpost,rest⟩ := h
  exact ⟨I,O,D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,A,q,r,B,U,hpre,exact_trans hpost e,rest⟩

theorem atReturn_flat_iff :
    JdTagged V (fcBlock (fcBlock Y a) b) ↔ JdTagged V (fcBlock Y (b*a)) :=
  ⟨fun h => h.post (jdNest Y b a).1, fun h => h.post (jdNest Y b a).2⟩

theorem atReturn_flat (h : JdTagged V (fcBlock (fcBlock Y a) b)) :
    JdTagged V (fcBlock Y (b*a)) := atReturn_flat_iff.mp h

theorem atReturn_length (h : JdTagged V (fcBlock (fcBlock Y a) b)) (hn : n = b*a) :
    JdTagged V (fcBlock Y n) := by
  rw [hn]
  exact atReturn_flat h

theorem atReturn_square (h : JdTagged V (fcBlock (fcBlock Y (p*v)) (L^2))) :
    JdTagged V (fcBlock Y (p*L^2*v)) :=
  atReturn_length h (by rw [Nat.mul_comm p (L^2),Nat.mul_assoc])

end QuantumCommon
