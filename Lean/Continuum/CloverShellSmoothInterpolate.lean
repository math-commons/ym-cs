import CloverShellSmoothFourth
/-! Exact integer interpolation at four odd offsets, with a remainder in fourth differences. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def oddFormula (a b c d : ℂ) := (35*a - 35*b + 21*c - 5*d)/16
def errorFormula (a b c d : ℂ) := (16*a + 29*b + 20*c + 5*d)/16

lemma odd_constant (x : ℂ) : oddFormula x x x x = x := by unfold oddFormula; ring

set_option maxHeartbeats 700000 in
lemma odd_remainder (U : ℕ → ℂ) (d s : ℕ) :
    U s = oddFormula (U (s+1*d)) (U (s+3*d)) (U (s+5*d)) (U (s+7*d)) +
    errorFormula (variation d U 4 (s+0*d)) (variation d U 4 (s+1*d))
      (variation d U 4 (s+2*d)) (variation d U 4 (s+3*d)) := by
  have t (i : ℕ) : s+i*d+d = s+(i+1)*d := by ring
  simp only [variation,t,oddFormula,errorFormula]
  rw [Nat.zero_mul,Nat.add_zero]
  ring

end Unpaired

end YMCS.Marked.Shell
end
