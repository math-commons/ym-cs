import EnergyPrice
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}

/-- Local inputs on the retained laws. The original partition functions
will enter only through positivity and the subprobability inequality. -/
structure Tubes (Y : Laws M) (B r C c d t : ℝ) : Prop where
  pure : Envelope Y.e B r C (t+2*c^2) d
  pair : Envelope Y.p B r C (t+2*c^2) d
  upper : 0 ≤ d
  scale : 1 ≤ B
  size : 16 ≤ r*B
  width : Wide M

namespace Tubes
variable (h : Tubes Y B r C c d t)

include h in
theorem moment (a : Prices c D) (v : Physical W X Y)
    (reg : W.Regular) (g : W.good) (w : W.positive) :
    Tilt W Y (treePrice M B C d D) (energyWeight t B) := by
  have e := v.regular reg
  have y := (v.run.pairs g).1
  have m := v.run.subprobability g
  have f := h.pure.relative (z := W.zE) h.width a h.upper h.scale h.size (fun V => (y V).left) Y.ie
    (fun k U => Complex.ofReal_injective (e.e.inv k U)) m.1 w.1
  have k := h.pair.relative (z := W.zP) h.width a h.upper h.scale h.size (fun V => (y V).right) Y.ip
    (fun k U => Complex.ofReal_injective (e.p.inv k U)) m.2 w.2
  have d₀ (V : Field M) : W.mixture Y V * exp (energyWeight t B V) =
      (Y.e V/W.zE * exp (energyWeight t B V) + Y.p V/W.zP * exp (energyWeight t B V))/2 := by
    unfold Laws.mixture
    ring
  constructor
  · simp_rw [d₀]
    exact (f.1.add k.1).div_const _
  · simp_rw [d₀]
    rw [integral_div,integral_add f.1 k.1]
    linarith only [f.2,k.2]

end Tubes

end
end YMCS.Torus.Vacuum.Forest
