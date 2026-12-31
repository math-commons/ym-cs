import ParityMomentMixed
/-!
# Reading the odd mark jets in the two mixed conditional covariances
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

include old ht q d m n in
theorem read_mixed :
    mixedResponse T u p₀ =
      α * cutoffPair T u f (oddJet (s.φ 1)) +
      α * cutoffPair T u g (oddJet (s.φ 0)) := by
  let y := p₀.ref
  let t := (has_gate s.move).pos
  have z (i : Fin 2) : oddJet (y.δ i) = oddJet (s.φ i) := by
    funext A
    let l := Wilson.path A
    have j := Clover.path_tangent A
    have x := jet_read (p:=s.p) (y.small i).valid.2 t (y.small i).rated j
    have b := jet_read (p:=s.p) (y.full i).valid.2 t (y.full i).rated j
    have e := (Complex.continuous_im.tendsto _).comp x
    have k := (Complex.continuous_im.tendsto _).comp b
    exact tendsto_nhds_unique e (k.congr fun w => by
      apply Complex.ofReal_injective
      simp only [Function.comp_def,← imag_second,Complex.sub_im,
        show ∀ X, (y.g i X).im = (y.g i 1).im from fun X => y.real i X 1,Complex.ofReal_sub]
      unfold Probe.second
      ring)
  have h₀ : (complexPair T u (y.g 0) (y.δ 1)).im =
      α * cutoffPair T u f (oddJet (y.δ 1)) := by
    exact mixed_read (s:=s.other (y.fixed 0) (y.small 1))
      q.right old ht T u d 0 1 (b:=p₀.leaf) (w:=p₀.smallLeaf)
      ⟨(y.fixed 0).valid,(y.fixed 0).pos,(y.fixed 0).rated⟩
      ⟨(y.small 1).valid,(y.small 1).pos,(y.small 1).rated⟩ m
  have h₁ : (complexPair T u (y.δ 0) (y.g 1)).im =
      α * cutoffPair T u g (oddJet (y.δ 0)) := by
    rw [complexPair,Response.exchange]
    exact mixed_read (s:=s.other (y.small 0) (y.fixed 1))
      q.left old ht T u d 1 0 (b:=p₀.leaf) (w:=p₀.smallLeaf)
      ⟨(y.fixed 1).valid,(y.fixed 1).pos,(y.fixed 1).rated⟩
      ⟨(y.small 0).valid,(y.small 0).pos,(y.small 0).rated⟩ n
  rw [z] at h₀ h₁
  exact congrArg₂ (· + ·) h₀ h₁

#print axioms read_mixed
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
