import NestRateSpan

noncomputable section
namespace NestOrder
open scoped ENNReal
open Set
set_option maxHeartbeats 1400000
variable {M : Type*} [AddCommMonoid M]

variable {P : Law M} {x y u : M}

def Process.domain (p : Process P) (u : M) : AddSubmonoid M where
  carrier := {x | ∃ n : ℕ, P (n•u) x}
  zero_mem' := ⟨0,p.drop _⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,by rw [add_smul]; exact p.join h g⟩

def Process.unit (p : Process P) (u : M) : p.domain u := ⟨u,1,by rw [one_smul]; exact p.refl _⟩

def Process.moves (p : Process P) (u : M) : Law (p.domain u) := fun x y => P x.val y.val

theorem Process.inside (p : Process P) (u : M) : Process (p.moves u) :=
  ⟨fun _ => p.refl _,fun a b => p.trans a b, fun a b => p.join a b,fun _ => p.drop _⟩

theorem Process.universal (p : Process P) (u : M) (x : p.domain u) :
    ∃ n : ℕ, p.moves u (n•p.unit u) x := by
  obtain ⟨n,h⟩ := x.property
  exact ⟨n,h⟩

abbrev Process.Spectrum (p : Process P) (u : M) := Panel (p.moves u) (p.unit u)

theorem Process.compact (p : Process P) (u : M) : CompactSpace (p.Spectrum u) :=
  compact_panel (p.universal u)

theorem Process.evaluate (p : Process P) (u : M) (x y : p.domain u)
    (h : ∃ n : ℕ, P (n•x.val) u) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ≤ span P x.val y.val ↔
    ∀ k : p.Spectrum u, ENNReal.ofReal t * ENNReal.ofReal (k.val y) ≤ ENNReal.ofReal (k.val x) := by
  have e := (p.inside u).test (x:=x) (y:=y) (p.universal u) h ht
  refine e.trans (forall_congr' fun k => ?_)
  rw [← ENNReal.ofReal_mul ht.le,ENNReal.ofReal_le_ofReal_iff (k.property.2.1 x)]

theorem positive_supply (lt : 0 < span P x y) (p : Process P) : ∃ n : ℕ, P (n•x) y := by
  by_contra bad
  apply lt.not_ge
  rw [← ENNReal.ofReal_zero,upper le_rfl]
  intro n _ m h
  by_cases e : m = 0
  · simp [e]
  apply (bad ⟨n,p.trans h ?_⟩).elim
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
  rw [succ_nsmul]
  simpa using p.join (p.drop (k•y)) (p.refl y)

theorem Process.span_mono (p : Process P) {z : M} (h : P y z) : span P x y ≤ span P x z :=
  iSup_le fun _ => iSup_le fun hn => iSup_le fun m => iSup_le fun e =>
    ratio hn (p.trans e (p.many h m))

theorem Process.span_anti (p : Process P) {z : M} (h : P x y) : span P y z ≤ span P x z :=
  iSup_le fun n => iSup_le fun hn => iSup_le fun _ => iSup_le fun e =>
    ratio hn (p.trans (p.many h n) e)

end NestOrder
#print axioms NestOrder.Process.domain
#print axioms NestOrder.Process.unit
#print axioms NestOrder.Process.moves
#print axioms NestOrder.Process.inside
#print axioms NestOrder.Process.universal
#print axioms NestOrder.Process.Spectrum
#print axioms NestOrder.Process.compact
#print axioms NestOrder.Process.evaluate
#print axioms NestOrder.positive_supply
#print axioms NestOrder.Process.span_mono
#print axioms NestOrder.Process.span_anti
