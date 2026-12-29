import LinearPath

/-!
# One cubic bound on an entire finite torus
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Metric Real
open scoped Topology Classical
namespace YMCS.Ward.Curvature
open YMCS.SpatialCost YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.RowSubstitution
open YMCS.Ward
variable {Y J X Z : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
variable {p : J → Y} {b : X → Z} {x : Z} {f : Z → Y} {r μ : ℝ} {hr : 0 ≤ r}
variable {F : Series X} {A g : X → Series J} {K B t : ℝ}

open YMCS.Torus YMCS.Torus.Prediction YMCS.Ward.Path
open YMCS.AnalyticHistory (tail axis color)
variable {M : Shape} {C : ℝ} {hm : 0 < μ}

open YMCS.ClassicalLift
variable {R : Stage J} {ε ρ : ℝ}


lemma price_nonneg (μ C : ℝ) : 0 ≤ Path.price μ C :=
  le_trans (by norm_num : (0:ℝ) ≤ 48^4) (le_max_right _ _)

theorem stage_power (hc : 0 ≤ C) (hb : 1 ≤ B)
    (u : ClassicalLift.potential R hm C) (v : ClassicalLift.ordinary R hm (C*B))
    (x : Site R.M) (F : Series (Link.Letter R.M))
    (law : Ward.Laws F (atSlot tail axis color R.A) (gradSlot tail axis color x R.A) 3) :
    cost (ClassicalLift.localWeight R hm x) (subst F (atSlot tail axis color R.A)) ≤
      B * (Path.price μ C * (R.b⁻¹)^3) * cost (w (locate ∘ tail) hm.le {locate x}) F := by
  have a : 0 < R.b := zero_lt_one.trans_le R.big
  have ht := inv_pos.mpr a
  rcases le_or_gt R.b⁻¹ (1/48) with h|h
  · have sh (x y : Path.Point R.M 1) :
        μ * dist (resize R.b⁻¹ x) (resize R.b⁻¹ y) ≤ μ/48 * dist x y := by
      rw [Path.scaled ht.le,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hm.le).trans_eq
        (by ring)) dist_nonneg
    have q := split_rows R.p locate (resize R.b⁻¹) R.A ht hc hb (actualGrid _)
      sh u v R.side hm x
    exact (q.transport hm.le law).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (zero_le_one.trans hb)) (nonneg ..))
  have t := inv_le_one_of_one_le₀ R.big
  have sh (x y : Path.Point R.M 1) :
      μ * dist (resize R.b⁻¹ x) (resize R.b⁻¹ y) ≤ μ * dist x y := by
    rw [Path.scaled ht.le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg t) hm.le
  have e := AbsoluteComposition.move R.p hm.le (locate ∘ tail) hm.le {locate x} (resize R.b⁻¹)
    F (atSlot tail axis color R.A) sh (fun i => (u i.2 i.1.1 i.1.2).trans (min_le_left _ _))
  rw [Set.image_singleton] at e
  refine e.trans (le_mul_of_one_le_left (nonneg _ _) (one_le_mul_of_one_le_of_one_le hb ?_))
  have g : 1 ≤ (48:ℝ)^3 * (R.b⁻¹)^3 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  exact g.trans (mul_le_mul_of_nonneg_right
    ((by norm_num : (48:ℝ)^3 ≤ 48^4).trans (le_max_right _ _)) (by positivity))

theorem linear_defect {W : Weight (J →₀ ℕ)} {E : Series J}
    (e : ClassicalLift.Defect R hm ρ ε 1 W E)
    (hc : 0 ≤ C) (hb : 1 ≤ B) (hρ : ρ ≠ 0)
    (u : potential R hm C) (v : ordinary R hm (C*B)) :
    cost W E ≤ ε * Path.price μ C * R.b⁻¹ * B := by
  obtain ⟨x,F,L,hL,m,old,low,vac,rfl⟩ := e
  have t : 0 < R.b := zero_lt_one.trans_le R.big
  let g : Link.Column R.M → Series J := fun j => Path.gauge x j.1 (R.A j.2)
  have z := Link.thirdPower vac hρ low (atSlot tail axis color R.A) g
  have y := stage_power hc hb u v x F z
  have q := price_nonneg μ C
  refine ((m _).trans (mul_le_mul_of_nonneg_left y hL)).trans ?_
  rw [one_pow,one_mul] at old
  convert mul_le_mul_of_nonneg_right old
    (by positivity : 0 ≤ B * (Path.price μ C * R.b⁻¹^3)) using 1
  · ring
  · field_simp

#print axioms price_nonneg
#print axioms stage_power
#print axioms linear_defect

end YMCS.Ward.Curvature
