import CatalystCenterPetz.CatalystCenterReduction

noncomputable section
namespace QuantumSynergy
open Matrix CatalystCenterPetz

variable (q : ℕ)

def small (q h : ℕ) : ℝ := (1 / (h : ℝ)) ^ ((q+4)*h)
def large (h : ℕ) : ℝ := (1 - small q h) / ((h : ℝ) - 1)
def common (h : ℕ) : ℝ := large q h - small q h
def peak (h : ℕ) : ℝ := ((h : ℝ)-2) * large q h - ((h : ℝ)-3) * small q h

def inputLaw {h : ℕ} (i : Fin h) (x : Fin (h+1)) : ℝ :=
  if x = 0 then common q h else if x = i.succ then peak q h else small q h
def outputLaw {h : ℕ} (i y : Fin h) : ℝ :=
  if y = i then small q h else large q h

def sourceAt (h : ℕ) : Experiment h (h+1) :=
  fun i => Matrix.diagonal fun x => (inputLaw q i x : ℂ)
def targetAt (h : ℕ) : Experiment h h :=
  fun i => Matrix.diagonal fun y => (outputLaw q i y : ℂ)

def taskIn (h : ℕ) := sourceAt 0 h
def taskOut (h : ℕ) := targetAt 0 h

end QuantumSynergy
