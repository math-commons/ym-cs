import JetOddSum
import ParityGaussianCluster
/-!
# Short-distance bound on the nonlinear remainder at level one

The normalization and physical powers refer to the unrestricted
interacting gauge integral. A bound on the linear comparison for one
choice of the input rows is enough.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.Cluster
open Vacuum.Comparison
variable {L g : ℝ} (m : ℕ+) (j : ℕ) (hL : 0 < L)

variable {p : Controls}

variable {R M : ℝ}

def oddRemainder (p : Controls) (R g d : ℝ) :=
  History.oddPrice p R * (g/4)^2 * d + p.rough * (g/4)^3 * d^2

theorem odd_error (hg : 0 < g) (hR : 0 ≤ R) (h : CloverRun m j hL p g)
    (v : h.Charts) (b : h.Projections v R) :
      |scaled m j g hL - h.linear v b / distance L (fraction m)| ≤
        oddRemainder p R g (distance L (fraction m)) := by
  have hd := (geom m hL).distance_pos
  have hz : 0 < running (L:=L) m g := mul_pos hd (by positivity)
  have a := h.odd_estimate v b hz hR
  rw [initial_value m j hL hg] at a
  rw [show scaled m j g hL - h.linear v b / distance L (fraction m) =
    (distance L (fraction m) * scaled m j g hL - h.linear v b) /
      distance L (fraction m) by rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact a.trans_eq (by unfold running oddRemainder; ring)


def LinearTest (p : Controls) (R M g : ℝ) :=
  ∃ h : CloverRun m j hL p g, ∃ v : h.Charts, ∃ b : h.Projections v R,
    h.linear v b ≤ distance L (fraction m) * model m g j + M * distance L (fraction m)^2

theorem finite_odd (hg : 0 < g) (hR : 0 ≤ R) (test : LinearTest m j hL p R M g) :
    scaled m j g hL ≤ -(2 * reserve g) + M * distance L (fraction m) +
      oddRemainder p R g (distance L (fraction m)) := by
  obtain ⟨h,v,b,lin⟩ := test
  have d := (geom m hL).distance_pos
  have q : h.linear v b / distance L (fraction m) ≤ model m g j + M * distance L (fraction m) :=
    (div_le_iff₀ d).mpr (lin.trans_eq (by ring))
  have y := (abs_le.mp (odd_error m j hL hg hR h v b)).2
  linarith only [q,y,model_bound m hg j]

#print axioms odd_error
#print axioms finite_odd
end YMCS.Torus.ParityClover.Grid
end
