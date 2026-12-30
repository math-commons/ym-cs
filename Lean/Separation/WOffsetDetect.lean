import WOffsetWeights
/-! Recover the value at the origin of a moving window from its continuous tests. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

variable {G : ∀ i, Plane.Base (M i) → ℂ} {C : Area → ℂ}

def TestsAt (M : ℕ → Shape) (G : ∀ i, Plane.Base (M i) → ℂ) (C : Area → ℂ) :=
  ∀ f : Bump, Tendsto (fun i => ∑ y, (f.price (M i) y:ℂ)*G i y) atTop
    (𝓝 (∫ y, (f.fn y:ℂ)*C y ∂areaLaw))

lemma TestsAt.diff (g : TestsAt M G C) (r : RefinesSpace M) (c : Continuous C)
    {f : Bump} (m : 0 < f.mass) :
    Tendsto (fun i => ∑ y, (weight f (M i) y:ℂ)*(G i y-C (chart (M i) y))) atTop (𝓝 0) := by
  have a := ((g f).sub (price_quad r c f)).div (f.mass_limit r).ofReal
    (Complex.ofReal_ne_zero.mpr m.ne')
  rw [sub_self,zero_div] at a
  refine a.congr fun i => ?_
  rw [Pi.div_apply,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro y _
  simp only [weight,Complex.ofReal_div]
  ring

theorem TestsAt.detect (g : TestsAt M G C) (r : RefinesSpace M) (c : Continuous C)
    (stable : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ v : (i : ℕ) → Plane.Base (M (j i)),
      Tendsto (fun i => chart _ (v i)) atTop (𝓝 0) →
      Tendsto (fun i => G (j i) 0-G (j i) (v i)) atTop (𝓝 0)) :
    Tendsto (fun i => G i 0) atTop (𝓝 (C 0)) := by
  obtain ⟨f,m,p⟩ := weights_small
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  suffices a : Tendsto (fun i => G i 0-C 0) atTop (𝓝 0) by simpa using a.norm
  refine identify (fun i => G i 0-C 0) (fun i y => G i y-C (chart (M i) y))
    (fun k i => weight (f k) (M i)) (fun k => weights_good r (m k))
    (fun k => g.diff r c (m k)) ?_
  intro j b v w
  have z := p (M ∘ j) v w
  have h := (stable j b v z).add ((c.continuousAt.tendsto.comp z).sub_const (C 0))
  rw [sub_self,add_zero] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply]
  rw [sub_sub_sub_comm (G _ 0) (C 0),sub_eq_add_neg _ (C 0 - _),neg_sub]
  rfl

#print axioms TestsAt.detect

end YMCS.Torus.WilsonLoop.Time.Separation
