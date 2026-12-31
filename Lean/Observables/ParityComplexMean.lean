import ParityComplexSplit
import ParityDriftSplit
import ParitySignJet
/-!
# The inherited real bond is a real insertion for the moving mean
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)

def realJet (F : Field N → ℂ) (A : Fields N) := (jet F A).re

theorem test_lead {F : s.InputField} (a : s.TestField i F b) (r : s.noPhase F) :
    ReferenceLead F (realJet F) 1 := by
  have t := (has_gate s.move).pos
  refine ⟨(quad_jet (p:=s.p) t a.valid.2 a.rated).2,?_⟩
  intro V A hV
  have l := jet_read (p:=s.p) a.valid.2 t a.rated hV
  have c : (jet F A).im = 0 := by
    have y := (Complex.continuous_im.tendsto _).comp l
    have k (x : ℝ) : (Probe.second (fun r => F (V r)) x).im = 0 := by
      apply Complex.ofReal_injective
      rw [← imag_second,Complex.ofReal_zero]
      have z : (fun t => ((F (V t)).im:ℂ)) = fun _ => ((F 1).im:ℂ) :=
        funext fun t => congrArg Complex.ofReal (r _ _)
      rw [z,Probe.second]
      ring
    exact tendsto_nhds_unique y ((tendsto_const_nhds (x:=(0:ℝ))).congr fun x => (k x).symm)
  have y : ((1 * (realJet F A - realJet F 0):ℝ):ℂ) = jet F A := by
    apply Complex.ext <;> simp [realJet,jet_vanish,c]
  rw [y]
  exact l

def bondResponse (p : PairStep.Split a) (h : Fields (Cells.fine s.l s.M) → ℝ) :=
  mixedIntegral T u h (realJet p.prior)

include d old ht e in
theorem reference_mean (p : PairStep.Split a) (common : s.HasCommon) :
    WithinMean (Retained.markProbe s p.prior u) (bondResponse T u p h)
      (meanBudget s (Carry.weight p.bond) 2) := by
  let y := s.other p.carry (p.ref.fixed 1)
  have c : y.HasCommon := common
  obtain ⟨v₀,w⟩ := c.resolve (s.otherCarry p.carry (p.ref.fixed 1))
  have y₀ : ∀ i U V, (y.φ i U).im = (y.φ i V).im := by
    intro i
    fin_cases i
    · exact p.real
    exact p.ref.real 1
  obtain ⟨F,k,j⟩ := generated_reference (s:=y) v₀ old ht T e w 0 (test_lead (s:=s) (F:=p.prior) 0 p.carry p.real) y₀
  have a₁ := j u d
  rw [one_mul] at a₁
  refine ⟨bondResponse T u p h + (Degrees.ray u F 1).im,a₁,?_⟩
  rw [add_sub_cancel_left]
  exact MeanError.bound (s:=y) u k d

include d in
theorem residual_mean (p : PairStep.Split a) :
    WithinMean (Retained.markProbe s (fun U => a.field 0 U - p.prior U) u) 0
      (meanBudget s (Carry.weight p.smallBond) 1) := by
  obtain ⟨v₀⟩ := (s.otherCarry p.inherited (p.ref.fixed 1)).has_rows
  obtain ⟨F,k,j⟩ := generated_small v₀ 0
  refine ⟨(Degrees.ray u F 1).im,j u d,?_⟩
  rw [sub_zero]
  exact MeanError.bound (s:=s.other p.inherited (p.ref.fixed 1)) u k d

#print axioms test_lead
#print axioms reference_mean
#print axioms residual_mean
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
