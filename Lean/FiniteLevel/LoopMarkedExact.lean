import LoopMarkedStill

/-!
# Matching the Taylor price with the true marked exponent over the clipped chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation

lemma physical_disc (src : ExactSource s E t b ε δ G) :
    0 < ε ∧ 0 < δ ∧ δ ≤ scaleHigh s := by
  obtain ⟨P,ξ,A,rfl,rfl,a,_⟩ := src
  have y := P.tp.trans_le P.td
  refine ⟨P.tp,y,?_⟩
  have small : P.δ ≤ P.r := by
    have z := (div_le_iff₀ P.rp).mp P.ball
    nlinarith [mul_le_mul_of_nonneg_right P.hc y.le,P.rp]
  rw [a.radius,highRadius] at small
  exact small.trans (div_le_self (positive_high s).le (Real.one_le_exp (by norm_num)))

lemma read_pull (src : ExactSource s E t b ε δ G)
    (w : Allows p hσ a S ξ)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε))
    (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) :
    BoundMarks.value s ε X x (pull S (still ∘ S) R) =
      BoundMarks.value s ε X x (subst R S) := by
  obtain ⟨hε,_,d⟩ := physical_disc src
  have z := high_ball (positive_high s) hε zero_lt_one (by rwa [one_mul]) ((box_balls X).mp h)
  have hz : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1 := fun i =>
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ _).trans z)
  rw [joint_live s ε X x hx hz,joint_live s ε X x hx hz,pull,map_sub,map_sub,
    subst_still p hσ a S R w _ x hz hx,subst_still p hσ a S R w _ x (by simp) hx,
    sub_self,sub_zero]

theorem read_represents (src : ExactSource s E t b ε δ G)
    (w : Allows p hσ a S ξ) {Y : Series J}
    (h : Represents s E e t b G ε δ (fun i => pull S (still ∘ S) (F i))
      (pull S (still ∘ S) R) Y) :
    Represents s E e t b G ε δ (fun i => subst (F i) S) (subst R S) Y := by
  intro x hx v hv m K
  obtain ⟨w₀,d⟩ := h x hx v hv m K
  obtain ⟨hε,hδ,_⟩ := physical_disc src
  have g := div_pos hδ hε
  have y := normalize g (biased s (fun i => subst (F i) S) E t G ε δ x K)
    (biased s (fun i => pull S (still ∘ S) (F i)) E t G ε δ x K)
    (fun X => BoundMarks.value s ε X x (subst R S))
    1 one_ne_zero (fun X hX => by
      rw [one_mul,biased,biased,all_values,all_values]
      simp only [fun i => read_pull p hσ a S (F i) src w X hX x hx]) w₀
  refine ⟨y.1,d.trans (Eq.trans ?_ y.2.symm)⟩
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple) g).full] with X hX
  exact congrArg (_ * ·) (read_pull p hσ a S R src w X hX x hx)

include u c in
theorem inherited [Countable J]
    (src : ExactSource s E t b ε δ G)
    (h : 0 ≤ ξ) (w : Allows p hσ a S ξ)
    (loc : ∀ x, demand hσ a F q x * (2*ξ) ≤ 1/2) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤
        2 * Real.exp 8 * (cost (incoming hσ a o) R * (2*ξ)) * (1048576*ε/δ)^2 ∧
      Represents s E e t b G ε δ (fun i => subst (F i) S) (subst R S) Y := by
  obtain ⟨Y,z,j⟩ := pull_row p e u c hσ a S (still ∘ S) F q R o src
    (mul_nonneg zero_le_two h) (Allows.eligible p hσ a S h w) loc
  exact ⟨Y,z,read_represents p e hσ a S F R src w j⟩

#print axioms physical_disc
#print axioms read_pull
#print axioms read_represents
#print axioms inherited
end YMCS.Torus.WilsonLoop.Marked
