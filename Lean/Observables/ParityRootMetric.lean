import ParityRootDecay
/-!
# Transfer exponential decay to the origin of a power series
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

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)
variable (s : Spatial p γ D)

theorem site_sum (x : Site N) {μ : ℝ} (a : 0 < μ) :
    ∑ y : Site N, exp (-μ * dist (locate y) (locate x)) ≤ RootCount.price 4 μ 0 := by
  let f (y : Site N) := ((0:Fin 4),YMCS.Ward.Path.offset x y)
  have h : Function.Injective f := fun _ _ e => WilsonFree.offset_inj _ (Prod.mk.inj e).2
  apply RootCount.shells a _ f h
  intro y i
  rw [add_zero]
  exact (actualGrid N).axis _ _ _

include s in
theorem Spatial.rate : 0 < γ / l.val ∧ γ / l.val ≤ p.s₂.r :=
  ⟨div_pos s.live (by positivity),
    (div_le_self s.live.le (by exact_mod_cast l.pos)).trans s.slow⟩

include s in
lemma decay_charge {M : Shape} (x : Site (Cells.fine l M)) (i j : Free l M)
    (m : AngleSlot (Cells.fine l M) →₀ ℕ) (c : Axis) (b : (i.val,c) ∈ m.support) :
    exp (-γ * dist (anchor l M i) (anchor l M j)) ≤
      exp (-(γ / l.val) * dist (locate x) (locate j.val.1)) *
        (siteCost p.s₂.r p.s₂.disk.data.pos.le x).val m := by
  let S := {locate x} ∪ (locate ∘ YMCS.AnalyticHistory.tail) '' (m.support : Set _)
  have h : dist (locate x) (locate i.val.1) ≤ Metric.diam S :=
    Metric.dist_le_diam_of_mem (Set.toFinite S).isBounded
      (Or.inl rfl) (Or.inr ⟨(i.val,c),b,rfl⟩)
  have q := mul_le_mul_of_nonneg_left
    (dist_triangle (locate x) (locate i.val.1) (locate j.val.1)) s.rate.1.le
  have e := mul_le_mul s.rate.2 h dist_nonneg p.s₂.disk.data.pos.le
  change _ ≤ _ * exp (p.s₂.r * Metric.diam S)
  rw [anchor,anchor,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),
    ← Real.exp_add,Real.exp_le_exp]
  rw [show -γ * (1 / (l.val:ℝ) * dist (locate i.val.1) (locate j.val.1)) =
    -(γ / l.val) * dist (locate i.val.1) (locate j.val.1) by ring]
  linarith only [q,e]

#print axioms site_sum
#print axioms Spatial.rate
#print axioms decay_charge
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
