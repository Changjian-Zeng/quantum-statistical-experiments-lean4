import QuantumCommon.SpinTransfer
import QuantumCommon.SpinRows
import QuantumCommon.SpinMatch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {I : Type} {n m k : ℕ}

theorem spin_task_iff (A B : I → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i, (A i)ᴴ = A i) (hb : ∀ i, (B i)ᴴ = B i) (ε : I → ℝ) :
    spinTask k (fun i => tensorPowerMat (A i) n) (fun i => tensorPowerMat (B i) m) ε ↔
      spinTask k (fun i => spinImage (A i) n) (fun i => spinImage (B i) m) ε := by
  obtain ⟨Φ,Ψ,h⟩ := spin_universal n
  obtain ⟨Φ',Ψ',h'⟩ := spin_universal m
  constructor
  · exact spin_task_map Φ' Ψ _ _ _ _ (fun i => (h _ (ha i)).2) (fun i => (h' _ (hb i)).1)
  · exact spin_task_map Ψ' Φ _ _ _ _ (fun i => (h _ (ha i)).1) (fun i => (h' _ (hb i)).2)

theorem spin_distance_equal (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : Aᴴ = A) (hb : Bᴴ = B) (ε : ℝ) :
    spinNear (tensorPowerMat A n) (tensorPowerMat B n) ε ↔
      spinNear (spinImage A n) (spinImage B n) ε := by
  obtain ⟨Φ,Ψ,h⟩ := spin_universal n
  constructor
  · intro he
    have hh := spin_near_map Φ he
    rwa [(h _ ha).1,(h _ hb).1] at hh
  · intro he
    have hh := spin_near_map Ψ he
    rwa [(h _ ha).2,(h _ hb).2] at hh

def spinPairInput (X Y : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (a : Bool) :=
  tensorPowerMat (if a then Y else X) n

def spinPairRows (p q c s : ℝ) (n : ℕ) (a : Bool) :=
  if a then spinRow q c s n else spinFirst p n

theorem spin_pair_task {X Y : Matrix (Fin 2) (Fin 2) ℂ} {p q c s : ℝ}
    (h : ∀ r, spinPairExact X Y p q c s r) (ε : Bool → ℝ) :
    spinTask k (spinPairInput X Y n) (spinPairInput X Y m) ε ↔
      spinTask k (fun i => blockDiagonal' (spinPairRows p q c s n i))
        (fun i => blockDiagonal' (spinPairRows p q c s m i)) ε := by
  obtain ⟨Φ,Ψ,f,g,u,v⟩ := h n
  obtain ⟨Φ',Ψ',f',g',u',v'⟩ := h m
  rw [spin_first_blocks] at f g f' g'
  rw [spin_second_blocks] at u v u' v'
  constructor
  · apply spin_task_map Φ' Ψ
    · rintro (_|_)
      · exact g
      · exact v
    · rintro (_|_)
      · exact f'
      · exact u'
  · apply spin_task_map Ψ' Φ
    · rintro (_|_)
      · exact f
      · exact u
    · rintro (_|_)
      · exact g'
      · exact v'

end QuantumCommon
