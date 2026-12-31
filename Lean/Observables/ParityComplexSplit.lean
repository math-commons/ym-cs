import ParityComplexCost
/-!
# The actual covariance with two mixed complex corrections and a bounded tail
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


def referenceResponse (p : PairStep.Split a) (α : ℝ) (h f g : Fields (Cells.fine s.l s.M) → ℝ) :=
  rayCumulant (s:=s.other (p.ref.fixed 0) (p.ref.fixed 1)) u T α h f g

def mixedResponse (p : PairStep.Split a) :=
  (complexPair T u (p.ref.g 0) (p.ref.δ 1)).im +
  (complexPair T u (p.ref.δ 0) (p.ref.g 1)).im

def pairTail (p : PairStep.Split a) :=
  s.directCost p.leaf p.smallLeaf + s.pairError p.smallLeaf p.smallLeaf 1

private lemma sum_im (x y : ℝ → ℂ) (t : ℝ) :
    (Probe.second (fun r => x r + y r) t).im =
      (Probe.second x t).im + (Probe.second y t).im := by
  rw [← Complex.add_im]
  congr 1
  unfold Probe.second
  ring

set_option maxHeartbeats 1000000 in
lemma probe_partition (p : PairStep.Split a) (t : ℝ) :
    directProbe s u t =
      directProbe (s.other (p.ref.fixed 0) (p.ref.fixed 1)) u t +
      directProbe (s.other (p.ref.fixed 0) (p.ref.small 1)) u t +
      directProbe (s.other (p.ref.small 0) (p.ref.fixed 1)) u t +
      directProbe (s.other (p.ref.small 0) (p.ref.small 1)) u t := by
  have z (V) : s.covariance V =
      (s.other (p.ref.fixed 0) (p.ref.fixed 1)).covariance V +
      (s.other (p.ref.fixed 0) (p.ref.small 1)).covariance V +
      (s.other (p.ref.small 0) (p.ref.fixed 1)).covariance V +
      (s.other (p.ref.small 0) (p.ref.small 1)).covariance V := by
    have k : s.cross (p.ref.δ 0) (s.φ 1) V =
        s.cross (p.ref.δ 0) (p.ref.g 1) V + s.cross (p.ref.δ 0) (p.ref.δ 1) V := by
      rw [← p.ref.add 1]
      exact s.cross_add_right V (p.ref.fixed 1).valid.1 (p.ref.small 1).valid.1
        (p.ref.small 0).valid.1
    rw [p.ref.identity,k,← add_assoc]
    rw [PairStep.cross_eq,PairStep.cross_eq,PairStep.cross_eq,PairStep.cross_eq]
    rfl
  simp only [directProbe,z,sum_im]
  rfl

set_option maxHeartbeats 1600000 in
include old ht d shared e m n in
theorem direct_split :
    WithinMean (directProbe s u) (referenceResponse T u p₀ α h f g + mixedResponse T u p₀)
      (pairTail p₀) := by
  let b := p₀.ref
  let y := s.other (b.fixed 0) (b.fixed 1)
  have realMarks : ∀ i U V, (y.φ i U).im = (y.φ i V).im := by
    intro i
    fin_cases i
    · exact b.real 0
    exact b.real 1
  have z := Resolution.direct_second (s:=y) q.realPair u shared.pair d realMarks old ht T e m n
  have x := direct_cost q.realPair u d (N:=3) z
  have r := mixed_cost q.right old ht T u d
    (b:=p₀.leaf) (w:=p₀.smallLeaf)
    ⟨(b.fixed 0).valid,(b.fixed 0).pos,(b.fixed 0).rated⟩
    ⟨(b.small 1).valid,(b.small 1).pos,(b.small 1).rated⟩
  have l := mixed_cost q.left old ht T u d
    (b:=p₀.smallLeaf) (w:=p₀.leaf)
    ⟨(b.small 0).valid,(b.small 0).pos,(b.small 0).rated⟩
    ⟨(b.fixed 1).valid,(b.fixed 1).pos,(b.fixed 1).rated⟩
  obtain ⟨v⟩ := (s.otherCarry (b.small 0) (b.small 1)).has_rows
  have t := lowest_cost v u d
  have w := ((x.add r).add l).add t
  rw [add_zero,add_assoc (rayCumulant _ _ _ _ _ _)] at w
  have y₀ : retainedBudget y 3 +
      retainedBudget (s.other (b.fixed 0) (b.small 1)) 2 +
      retainedBudget (s.other (b.small 0) (b.fixed 1)) 2 +
      retainedBudget (s.other (b.small 0) (b.small 1)) 1 = pairTail p₀ := by
    change s.pairError p₀.leaf p₀.leaf 3 + s.pairError p₀.leaf p₀.smallLeaf 2 +
      s.pairError p₀.smallLeaf p₀.leaf 2 + s.pairError p₀.smallLeaf p₀.smallLeaf 1 = _
    simp [pairTail,PairStep.directCost,PairStep.pairError]
    ring
  rw [y₀] at w
  exact w.congr fun t => (probe_partition u p₀ t).symm

#print axioms probe_partition
#print axioms direct_split
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
