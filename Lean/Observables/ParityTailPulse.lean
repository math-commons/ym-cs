import ParityTailDecay
import ParityRootMetric
import ParitySignAxis
import ParityTailHistory
/-!
# Single Gaussian coordinates before transport
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}
open YMCS.Descent.First Real
variable {q : Setup l τ 0} {C μ D : ℝ}
open Torus.Prediction Torus.ParityClover YMCS.Triple
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {γ : ℝ}

theorem high_fades (v : Passage r X z ρ) (T : v.Core) (s₀ : Phase.Spatial p γ D)
    (j : Free l v.w.M) (c : Axis) (m : μ ≤ γ / l.val) :
    Fades (v.high T (Slice.pulse j c).ofLp) j.val.1 μ (v.w.ε * D) := by
  intro i
  change |fill (Slice.offset T v.w.ε (Slice.pulse j c).ofLp) i.1 i.2| ≤ _
  rw [fill]
  split
  · rw [Pi.zero_apply,abs_zero]
    exact mul_nonneg (mul_nonneg v.w.he.le s₀.pos.le) (exp_pos _).le
  next h =>
    let k : Free l v.w.M := ⟨i.1,h⟩
    have t := (PiLp.norm_apply_le (Slice.offset T v.w.ε (Slice.pulse j c).ofLp k) i.2).trans
      (Phase.root_fall v T s₀ (Slice.pulse j c).ofLp j (by intro u d; simp [Slice.pulse,d])
        (by simp [Slice.pulse,axis_norm]) k)
    rw [Real.norm_eq_abs] at t
    refine t.trans ?_
    rw [anchor,anchor,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),← mul_assoc]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg v.w.he.le s₀.pos.le)
    rw [← mul_assoc,show -γ * (1 / (l.val:ℝ)) = -(γ / l.val) by ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg m) dist_nonneg

theorem shell (a : 0 < μ) (x : Site (Cells.fine l M)) :
    ∑ j : Free l M, exp (-μ * siteGap x j.val.1) ≤ RootCount.price 3 μ 0 := by
  let f (j : Free l M) := (j.val.2,YMCS.Ward.Path.offset x j.val.1)
  have b : Function.Injective f := by
    intro u v e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (WilsonFree.offset_inj _ q) p)
  refine RootCount.shells a (fun j : Free l M => siteGap x j.val.1) f b ?_
  intro j i
  rw [add_zero,WilsonLoop.Marked.Ball.Slot.PairSum.gap,dist_comm]
  exact (actualGrid (Cells.fine l M)).axis _ _ _

#print axioms high_fades
#print axioms shell
end Transport
end YMCS.Marked.XJ.Match.Compatible.Carry
end
