import CommonCore
import RestrictDisk
import SeparatePrices
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


variable {u v a : ℝ}

variable {D₀ R δ J : ℝ} {h : 0 < r} {ha : 0 < a} {G : Dens (fine l M)}
  {F : Dens M}


open Propagation.Assembly

def priceAt (K R ρ : ℝ) := (ρ^2)⁻¹ * R + 3*R + 3*R*ρ + max K (2*(3*R))*ρ^3/4

structure Tuned (R D₀ K ρ δ : ℝ) : Prop where
  ready : YMCS.ClassicalTail.Ready (3*R) D₀ (max K (2*(3*R))) ρ
  small : ρ ≤ 1
  room : R*ρ ≤ δ/2

theorem full_cost (hl : 2 ≤ l.val) (tune : Tuned R D₀ K ρ δ)
    (v₀ : ScoreRows.Propagation.Carries h K ρ t β A G)
    (z : Realized B h ha D K R D₀ δ J ρ t G F) :
    pays h.le (priceAt K R ρ) F := by
  obtain ⟨W,P,L,η,X,Z,_,_,b,_,_,st,_,_,_,rfl⟩ := z
  let Q := adjusted P L ρ
  let U := inherited Q.angled G
  have s := tune.ready
  have c := control h P L s.positive tune.small b tune.room s.room
  have y₀ := s.positive
  have p : pays h.le (max K (2*(3*R))*ρ^3) (Propagation.tail G) := fun i =>
    (v₀.2 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have z₀ := joint_step h Q c s hl p
  rw [Propagation.twice] at z₀
  have j : Rows loc (rawMark l M) h.le (1/2) X :=
    fun i => (st.1.shifted i).trans (s.room.trans (by norm_num))
  intro x
  rw [same_cost h.le l]
  have low : cost (w (rawMark l M) h.le {Slice.corner l M x}) (Q.low x) ≤ (ρ^2)⁻¹ * R := by
    have y₀ := b.low x
    rw [same_cost h.le l] at y₀
    change cost _ (energyAt ρ (P.low x)) ≤ _
    rw [energyAt,scaleCost,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((radial_price _ _ s.positive tune.small).trans y₀) (by positivity)
  have quad := (select_bound _ (2 ≤ ·) _).trans (c.quadratic x)
  have q₀ := move_cost loc (rawMark l M) h.le (Slice.corner l M x)
    (fromDegree 2 (Q.quad x)) j
  have y₁ := joins (half_bound h.le l M) j
  have v₁ := move_cost _ _ _ (Slice.corner l M x) (Q.rest x) y₁
  have v₂ := move_cost _ _ _ (Slice.corner l M x) (reduced U x) y₁
  exact (addCost _ _ _).trans (add_le_add ((addCost _ _ _).trans (add_le_add
    ((addCost _ _ _).trans (add_le_add low (q₀.trans quad))) (v₁.trans (c.remainder x))))
    (v₂.trans (reduced_price h.le z₀ x)))

end
end YMCS.Torus.Vacuum.Slice.Continuation
