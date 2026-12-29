import PriceCharge
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

lemma approximation_bound (b : SurfaceBound k) (q : 0 < g)
    (p : ∀ i, 0 < a i) (v : Tendsto a atTop (𝓝[>] 0)) (w : ℕ → ℝ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in atTop,
      dist (meanDiff a w g k i) (approximation a w g k R i) ≤ 3*C/R := by
  obtain ⟨C,δ,c,u,r⟩ := b g 1 q zero_lt_one
  refine ⟨C,?_⟩
  intro R t
  filter_upwards [(tendsto_nhdsWithin_iff.mp v).1.eventually (gt_mem_nhds u)] with i x
  have j := zero_lt_one.trans_le t
  have k₁ := (rounded j (p i)).1
  have y := r (p i) x (cube (roundSize R (a i))) (fun _ => t.trans k₁)
  have e := switch_price p w g k (testCube a R i)
  have v₁ : massVol (sides (a (testCube a R i).1) (testCube a R i).2) =
      (a i*(roundSize R (a i)).val)^3 := by simp [massVol,sides,testCube,cube]; ring
  rw [v₁] at e
  rw [← walls_eq] at y
  exact bound_difference j k₁ c.le e y.1 y.2

end
end YMCS.Torus.ObservationGrid
