import LevelOrbitChart
import Mathlib.Analysis.Complex.CoveringMap
/-!
# A branch shift on a connected domain is constant
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
lemma unique {X : Type} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (conn : IsPreconnected S) (hf : ContinuousOn f S)
    (eq : ∀ x ∈ S, Complex.exp (Complex.I*(f x : ℂ)) = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  have h : ContinuousOn (fun x => Complex.I*(f x : ℂ)) S :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf)
  have e := Complex.isCoveringMap_exp.constOn_of_comp conn h
    (fun u hu v hv => Subtype.ext ((eq u hu).trans (eq v hv).symm)) hx hy
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero e)

def Live (I : Laws M) (F : Field M → ℝ) (d : ℝ) :=
  Spread.ChartPhase I d F ∧ (∀ V, Small d V → I.a V ≠ 0) ∧
    ContinuousOn F {V | Small d V}

theorem Live.period (live : Live I F d) (inv : Slice.Admitted I.a)
    (h : Small d U) (v : Small d (rotate g U)) :
    Complex.exp (Complex.I*((F (rotate g U)-F U : ℝ) : ℂ)) = 1 := by
  obtain ⟨_,c,_,eq⟩ := live.1
  have w := eq _ v
  rw [inv.inv,← eq _ h] at w
  have x := mul_left_cancel₀ (show (‖I.a U‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr (live.2.1 U h)) w
  rw [Complex.ofReal_sub,mul_sub,Complex.exp_sub,x,div_self (Complex.exp_ne_zero _)]

#print axioms unique
#print axioms Live.period

end Orbit

end YMCS.Level.PureGuard
