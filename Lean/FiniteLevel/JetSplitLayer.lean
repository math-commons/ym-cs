import JetSplitError
import JetStationaryRecursion
import JetShadeTrace
/-!
# Attaching the split tests to the propagated fields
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
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open PairStep YMCS.Curvature.Scales

def Rule.meanPrice (r : Rule p) :=
  r.budget * powerPrice p.ε 6 + r.oddBudget * powerPrice p.ε 4

def Rule.pairPrice (r : Rule p) :=
  r.K^2 * powerPrice p.ε 8 + 2*(r.K*r.oddK * powerPrice p.ε 6) +
    r.oddK^2 * powerPrice p.ε 4

lemma Rule.meanPrice_pos (r : Rule p) : 0 < r.meanPrice := by
  have := r.budget_pos
  have := r.oddBudget_pos
  have := powerPrice_pos p.room.scale 6
  have := powerPrice_pos p.room.scale 4
  unfold meanPrice
  positivity

lemma Rule.pairPrice_pos (r : Rule p) : 0 < r.pairPrice := by
  have := r.K_pos
  have := r.oddK_pos
  have := powerPrice_pos p.room.scale 8
  have := powerPrice_pos p.room.scale 6
  have := powerPrice_pos p.room.scale 4
  unfold pairPrice
  positivity

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (R : Reference d.frame) (S : RealBond d.frame)
def splitTests : Split (w.old d) where
  leaf := r.leaf z w.β
  smallLeaf := r.oddLeaf z w.β
  bond := r.bond z w.β
  smallBond := r.oddBond z w.β
  ref := w.rawPair d R
  prior := S.ψ
  carry := ⟨S.valid,r.bond_pos w.hz w.start,S.size.here (r.threshold_floor.trans w.start)⟩
  real U V := (S.real U).trans (S.real V).symm
  inherited := ⟨valid_subtract d.valid S.valid,r.oddBond_pos w.hz w.prev.pos,
    S.error.here (r.threshold_floor.trans w.start)⟩

lemma mean_error :
    (w.splitTests d R S).meanError ≤ r.meanPrice * z^2 * (w.x*exp (-(r.c*w.x))) := by
  have f := w.fp
  have e := w.xp
  have k := r.budget_pos
  have m := powerPrice_pos p.room.scale 4
  have y := powerPrice_pos p.room.scale 6
  have g := w.odd_bond
  have t : weight (r.bond z w.β) ≤ r.budget * (w.F*w.x^3) * exp (-(r.c*w.x)) :=
    (w.bond_price d).trans (mul_le_mul_of_nonneg_left w.decay_double (by
      change 0 ≤ r.budget * (w.F*w.x^3)
      positivity))
  change weight (r.bond z w.β) * (powerPrice p.ε 6 / w.F^3) +
    weight (r.oddBond z w.β) * (powerPrice p.ε 4 / w.F^2) ≤ _
  calc
    _ ≤ r.budget * (w.F*w.x^3) * exp (-(r.c*w.x)) * (powerPrice p.ε 6 / w.F^3) +
        r.oddBudget * w.x^3 * exp (-(r.c*w.x)) * (powerPrice p.ε 4 / w.F^2) := by gcongr
    _ = _ := by unfold Rule.meanPrice x; field_simp

#print axioms splitTests
#print axioms mean_error
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
