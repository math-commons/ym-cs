import CloverShellLayoutLarge
/-! The entropy cost on the comparison board depends on the chosen width, while the local decay rate does not. -/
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
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {e : Axis}

def radius (n : ℕ) := width n - 1

lemma exact_width (n : ℕ) : radius n+1 = width n := by unfold radius width; omega

lemma layout_board (n i : ℕ) : board (radius n) i = board 1 (4*(n+1)*i) := by
  unfold board span
  rw [exact_width,width,show 2*i*(8*(n+1)) = 2*(4*(n+1)*i)*(1+1) by ring]

def overhead (k : ℤ) (n : ℕ) (C : ℝ) :=
  tariff k * ((radius n:ℝ)+1)^3 + C*(4*((n:ℝ)+1))^3/8 + 1

lemma overhead_pos (k : ℤ) (n : ℕ) (q : 0 ≤ C) : 0 < overhead k n C := by
  have := tariff_nn k
  unfold overhead
  positivity

theorem terminal_wide (p : 0 ≤ β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*(n+1)*i) (Torus.gauge β)) (t : Real.log β ≤ (i:ℝ)^3)
    (y : Requires (radius n) i v f) :
    readout β k (board (radius n) i) (fill (radius n) i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * (overhead k n C - β*v/16)) := by
  unfold tiltedCube at q
  rw [← layout_board] at q
  have a := forced_large h (gauge_continuous β) (fun U => (gauge_pos β U).le) p q y
  refine ((terminal_bound p k _ _).trans (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,board_volume _ h,logRate,overhead]
  push_cast
  linarith only [t,show 0 ≤ (i:ℝ)^3 by positivity]

end Unpaired

end YMCS.Marked.Shell
end
