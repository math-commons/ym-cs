import ParityTailScale
/-!
# Exponential decay of the high plaquette Gram matrices, uniformly in depth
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
end Transport
open Transport Real
variable {q : Setup l τ 0} {C μ D γ : ℝ}
namespace Linked
variable (t : Linked r X ρ initial h) (j : Fin (h.n+1))

theorem high_covariance (a : Transport.Priced q C) (s₀ : Phase.Spatial p γ D)
    (m : 0 < μ) (e : μ ≤ q.s₂.r) (d : μ ≤ γ / l.val)
    (T : (t.edge j).Core) (x y : Face (t.edge 0).first.grid) :
    |t.highCov j T x y| ≤
      ((l.val:ℝ) * C^2 * D^2 * (3 * RootCount.price 3 (μ/2) 0) * exp (6*μ)) /
      ((l.val:ℝ)^j.val)^3 * exp (-(μ/2) * (siteGap (feet x) (feet y) / (l.val:ℝ)^j.val)) := by
  obtain ⟨o,b,u⟩ := (t.reaches_high j).decay a
  have hβ : 0 ≤ (t.frame 0).scale := by
    change 0 ≤ (t.frame (0 : Fin (h.n+1)).val).scale
    rw [← t.before 0]
    exact (t.edge 0).w.prev.pos.le
  let B := C / ((l.val:ℝ)^2)^j.val * ((t.edge j).w.ε * D)
  have c : ∀ k i f, |t.columnCurl j T k i f| ≤
      B * exp (-μ * siteGap (o (feet f)) k.val.1) := by
    intro k i f
    unfold B
    rw [mul_assoc]
    exact b _ _ _ _ m.le e (mul_nonneg (t.edge j).w.he.le s₀.pos.le)
      (high_fades (t.edge j) T s₀ k i d) f
  have g := gram_bound hβ m _ o c x y
  unfold B at g
  rw [t.square_scale] at g
  have hS := Transport.shell_pos (half_pos m)
  refine g.trans ((rescale m.le (by positivity) (by positivity) (u (feet x) (feet y))).trans_eq ?_)
  ring

end Linked
namespace Transport

def Uniform (p : Setup l τ 1) (A c : ℝ) : Prop :=
  ∀ {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
    {P : Controls} {s : Sample} {h : History 1 P z s}
    (t : Linked r X ρ initial h) (j : Fin (h.n+1)) (T : (t.edge j).Core)
    (x y : Face (t.edge 0).first.grid),
    |t.highCov j T x y| ≤ A / ((l.val:ℝ)^j.val)^3 *
      exp (-c * (siteGap (feet x) (feet y) / (l.val:ℝ)^j.val))

theorem uniform (p : Setup l τ 1) (ht : 0 < τ) (hc : 0 < C) (a : Transport.Priced q C) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ Uniform p A c := by
  obtain ⟨γ,D,s₀⟩ := Phase.spatial_exists p ht
  let μ := min q.s₂.r (γ / l.val)
  have m : 0 < μ := lt_min q.s₂.disk.data.pos (div_pos s₀.live (by positivity))
  have u := Transport.shell_pos (half_pos m)
  have d := s₀.pos
  refine ⟨(l.val:ℝ) * C^2 * D^2 * (3 * RootCount.price 3 (μ/2) 0) * exp (6*μ),
    μ/2,by positivity,half_pos m,?_⟩
  intro r X z ρ initial P s h t j
  exact t.high_covariance j a s₀ m (min_le_left _ _) (min_le_right _ _)

#print axioms Linked.high_covariance
#print axioms uniform
end Transport
end YMCS.Marked.XJ.Match.Compatible.Carry
end
