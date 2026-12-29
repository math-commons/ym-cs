import FoldGerm
import FoldChord
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

/-- One room for a chain of small frame changes, independent of shape. -/
structure Room (ρ b r : ℝ) : Prop where
  pos : 0 < ρ
  width : 0 < r
  cap : 6*r ≤ b*ρ
  log : LogRoom (24*r)
  disk : 48*r ≤ ρ
  translation : SpinRadius ρ (48*r)

theorem rooms (h : 0 < ρ) (p : 0 < b) : ∃ r, Room ρ b r := by
  obtain ⟨u,d,q⟩ := log_room
  obtain ⟨δ,e,m,j⟩ := spin_radius h
  let r := min (u/24) (min (δ/48) (b*ρ/6))
  have x : 24*r ≤ u := by linarith only [show r ≤ u/24 from min_le_left _ _]
  have y : 48*r ≤ δ := by
    have a : r ≤ δ/48 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have a : r ≤ b*ρ/6 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨r,h,by unfold r; positivity,by linarith only [a],
    fun U f => q U (f.trans_le x),y.trans m,fun U f => j _ (f.trans_le y)⟩

variable (c : Room ρ b r)
include c

lemma Room.log3 {A : SU} (m : op.d A 1 < 3*r) :
    Angular.put (Angular.angle A) = A ∧
    ∀ i, |Angular.angle A i| ≤ 2 * op.d A 1 :=
  c.log A (by linarith only [c.width,m])

lemma Room.field (m : Small (3*r) U) :
    ‖logAngles ρ U‖ ≤ b ∧ U = expPoint (2*ρ) (logAngles ρ U) := by
  have q := c.pos
  have w : 0 ≤ b := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by norm_num) c.width.le).trans c.cap) q
  constructor
  · refine (pi_norm_le_iff_of_nonneg w).mpr fun i => ?_
    rw [logAngles,coordinates,Function.comp_apply,Real.norm_eq_abs,abs_div,abs_of_pos q,
      div_le_iff₀ q]
    linarith only [(c.log3 (m i.1)).2 i.2,m i.1,c.cap]
  funext i
  change U i = Angular.put (ScoreRows.Propagation.atField (2*ρ/2) (logAngles ρ U) i)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have z : ScoreRows.Propagation.atField ρ (logAngles ρ U) i = Angular.angle (U i) := by
    funext j
    exact mul_div_cancel₀ _ q.ne'
  rw [z,(c.log3 (m i)).1]

lemma Room.rotation {F : Series (Letter M)} (f : Gauge F ρ)
    (s : ∀ i, op.d (g i) 1 < 24*r) (m : Small (3*r) U) :
    evaluateReal F (logAngles ρ U) = evaluateReal F (logAngles ρ (rotate g U)) := by
  let p : Data M := (Angular.angle ∘ g,Angular.angle ∘ U)
  have a : 0 < 48*r := by have := c.width; positivity
  have u : ‖p‖ < 48*r := by
    rw [Prod.norm_def,max_lt_iff]
    constructor
    · exact (pi_norm_lt_iff a).mpr fun i => (pi_norm_lt_iff a).mpr fun j =>
        (Real.norm_eq_abs _).trans_lt (by
          simp only [p,Function.comp_apply]; linarith only [(c.log _ (s i)).2 j,s i])
    · exact (pi_norm_lt_iff a).mpr fun i => (pi_norm_lt_iff a).mpr fun j =>
        (Real.norm_eq_abs _).trans_lt (by
          simp only [p,Function.comp_apply]; linarith only [(c.log3 (m i)).2 j,m i,c.width])
  have e : leftSide ρ p = logAngles ρ (rotate g U) := by
    funext j
    simp only [leftSide,coordinates,translated,triple,p,Function.comp_apply,
      (c.log _ (s _)).1,(c.log3 (m _)).1,logAngles,rotate]
  rw [← e,gauge_ball c.pos a c.disk c.translation f u]
  rfl

end
end YMCS.Torus.Vacuum.Forest.Fold
