import ParityPhaseStart
import ParityPolarHistory
/-!
# Transport of the leading phase with the Schur response

Existence of the account suffices. Its site costs are measured on
the current grid and are independent of the number of previous cuts.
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
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open scoped ContDiff
open Torus.Vacuum.Germ Torus.WilsonLoop.Marked.Ball.Slot
local notation "phaseOf" => Torus.ParityClover.Bare.turn
variable {V : ℝ → Field N} {A : Fields N}
variable {d : Frame r X z} {J : Laws d.grid} {m : d.Response}

def Charged (J : Laws d.grid) (m : d.Response) := ∃ F : Account d, Tracks F J m

theorem splice {d' : Frame r X z} {J' : Laws d'.grid} (e : d = d') (a : HEq J J')
    (u : d'.Response) (k : Charged (d:=d) J (Frame.transfer e u)) :
    Charged (d:=d') J' u := by
  subst d'
  cases eq_of_heq a
  exact k

variable (v : Passage r X z ρ) (ht : 0 < τ) (T : v.Core)
  {a : Inherited (v.w.step v.d)} (q : Resolution a) {u : v.first.Response}

local instance phaseMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance phaseBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

lemma mean_key (g : u.Quadratic) (A : v.last.Tangent) :
    (v.edgeOf ht (v.form T)).K.mean u.H A - (v.edgeOf ht (v.form T)).K.mean u.H 0 =
      u.H (lowLift v.w.D A) - u.H 0 :=
  quadratic_mean (YMCS.Curvature.Block.Route.lowMap v.w.D)
    (YMCS.Curvature.Block.Route.highMap (v.form T)) u.h g.h A

include q in
theorem advance (c : Charged (d:=v.first) v.w.J u) (b : u.Quadratic) :
    Charged (d:=v.last) (v.w.J.out v.w.U.cut v.w.hs)
      (u.advance (v.edgeOf ht (v.form T)).K) := by
  letI : LinearOrder (Free (v.w.step v.d).l (v.w.step v.d).M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨F,f⟩ := c
  refine ⟨Account.addCut v q F,?_⟩
  intro V A y j
  have k := v.accepted_move ht y
  obtain ⟨g,o,e⟩ := f _ _ k (smooth_center v ht y j)
  refine ⟨g,?_,?_⟩
  · change Tendsto _ _ (𝓝 ((v.edgeOf ht (v.form T)).K.mean u.H A -
      (v.edgeOf ht (v.form T)).K.mean u.H 0))
    rw [mean_key v ht T b]
    exact o
  have w := (identity_limit y).eventually (near_chart (p:=p) (has_gate (v.w.step v.d).move))
  have g₀ : InPatch p (1:Field v.w.M) := ⟨0,by simpa using p.room.live.le,exp_zero p.t⟩
  have z : v.w.E.center 1 = 1 := by
    have i : v.w.E.center (V 0) = 1 := zero_of_jet k
    rw [zero_of_jet y] at i
    exact i
  filter_upwards [e,w.filter_mono nhdsWithin_le_nhds] with t i hi
  erw [Account.exact_step v q F _ hi,Account.exact_step v q F _ g₀,z]
  exact i

#print axioms splice
#print axioms advance
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
