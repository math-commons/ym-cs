import FlowTangent
/-!
# Recovery of the unscaled force from one-site readings along a nearby coupling sequence
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

theorem chosen (p : Candidate 1 l P) (n m : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    ∃ y : ℕ → ℝ, (∀ j, y j ∈ Set.Icc (1:ℝ) 2) ∧ Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun j => grad l n m j (y j)) atTop (𝓝 (force P n m x)) := by
  let d := force P n m x
  have g (j : ℕ) := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr
    (by norm_num : (1:ℝ) ≤ 2)) (penalty_cont l n m x d j)
  choose y e v using g
  have t (δ : ℝ) (a : 0 < δ) :
      ∀ᶠ j in atTop, |y j-x| + |grad l n m j (y j) - d| < δ := by
    filter_upwards [tangent p n m h a] with j q
    obtain ⟨z,b,w⟩ := q
    exact (v j b).trans_lt w
  refine ⟨y,e,Metric.tendsto_nhds.mpr fun δ a => ?_,Metric.tendsto_nhds.mpr fun δ a => ?_⟩
  · filter_upwards [t δ a] with j q
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt q
  filter_upwards [t δ a] with j q
  rw [Real.dist_eq]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt q

lemma scale_grad (k : ℤ) (n m j : ℕ) (x : ℝ) :
    scaleCost k n m j (base j * x) = x * grad k n m j x := by
  rw [grad_eq,scaleCost,response,size,delta]
  unfold unitBox
  ring

theorem recovery (p : Candidate 1 l P) (n m : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    ∃ b : ℕ → ℝ, (∀ j, PeriodBand j (b j)) ∧
      Tendsto (fun j => b j / base j) atTop (𝓝 x) ∧
      Tendsto (fun j => board l n m j (b j)) atTop (𝓝 (shapeValue P n m x)) ∧
      Tendsto (fun j => scaleCost l n m j (b j)) atTop (𝓝 (x * force P n m x)) := by
  obtain ⟨y,e,t,q⟩ := chosen p n m h
  refine ⟨fun j => base j * y j,fun j => rel j (e j),t.congr (fun j => ?_),
    path_limit p n m tendsto_id e t h,(t.mul q).congr fun j => (scale_grad _ _ _ _ _).symm⟩
  exact (mul_div_cancel_left₀ _ (base_pos j).ne').symm

#print axioms chosen
#print axioms scale_grad
#print axioms recovery

end YMCS.Marked.FiniteLevel.Flow
