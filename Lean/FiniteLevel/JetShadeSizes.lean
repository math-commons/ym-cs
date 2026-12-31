import JetShadeMove
/-!
# Uniform bounds for the imaginary components of the propagated fields
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.Curvature.Scales


namespace Rule
variable (r : Rule p) {z : ℝ}
def oddD := 2 * (r.B * (r.K * correctionPrice p))
def oddK := 2*exp 8 * (r.oddD * (l.val:ℝ)^3)

/-- Price of the newly produced imaginary field in units x⁶. -/
def background := r.K^2 * (exp (3*p.s₂.r) * powerPrice p.ε 4) +
  2 * (r.K * r.oddK * (4 * correctionPrice p))

def oddH := 2 * (r.B * (r.budget * correctionPrice p) +
  r.B * r.background * YMCS.Curvature.Scales.price r.c 3)

def oddBudget := 2*exp 8 * (r.oddH * (l.val:ℝ)^3)
def oddLeaf (z β : ℝ) := r.oddD * (z*β)^3
def oddBond (z β : ℝ) := r.oddH * (z*β)^3 * exp (-(r.c*(z*β)))

/-- Prices for the imaginary scalar increments in units
z x⁵ and z x², respectively. -/
def direct := r.K^2 * powerPrice p.ε 6 + 2*(r.K*r.oddK*powerPrice p.ε 4)
def passed := r.budget * powerPrice p.ε 4 + r.oddBudget * powerPrice p.ε 2

lemma oddD_pos : 0 < r.oddD := by
  have := r.K_pos
  have := r.pos
  have := correction_pos p
  unfold oddD
  positivity

lemma oddK_pos : 0 < r.oddK := by
  have := r.oddD_pos
  unfold oddK
  positivity

lemma background_pos : 0 < r.background := by
  have := r.K_pos
  have := r.oddK_pos
  have := powerPrice_pos p.room.scale 4
  have := correction_pos p
  unfold background
  positivity

lemma oddH_pos : 0 < r.oddH := by
  have := r.background_pos
  have := r.pos
  have := r.budget_pos
  have := r.decay
  have := correction_pos p
  unfold oddH YMCS.Curvature.Scales.price
  positivity

lemma oddBudget_pos : 0 < r.oddBudget := by
  have := r.oddH_pos
  unfold oddBudget
  positivity

lemma oddLeaf_pos (hz : 0 < z) (h : 0 < β) : 0 < r.oddLeaf z β :=
  mul_pos r.oddD_pos (pow_pos (mul_pos hz h) _)

lemma oddBond_pos (hz : 0 < z) (h : 0 < β) : 0 < r.oddBond z β :=
  mul_pos (mul_pos r.oddH_pos (pow_pos (mul_pos hz h) _)) (exp_pos _)

lemma direct_pos : 0 < r.direct := by
  have := r.K_pos
  have := r.oddK_pos
  have := powerPrice_pos p.room.scale 4
  have := powerPrice_pos p.room.scale 6
  unfold direct
  positivity

lemma passed_pos : 0 < r.passed := by
  have := r.budget_pos
  have := r.oddBudget_pos
  have := powerPrice_pos p.room.scale 4
  have := powerPrice_pos p.room.scale 2
  unfold passed
  positivity

#print axioms background_pos
#print axioms direct_pos
#print axioms passed_pos
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
