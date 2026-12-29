import WardScales

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {Y J X Z : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
    [PseudoMetricSpace Z] [Finite Z] (b : X → Z) (x : Z) (f : Z → Y)
    {r μ : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ μ) (F : Series X)
    (A g : X → Series J) {K t : ℝ}

open Real

/-- t is the reciprocal interval dilation. Only A needs to fit
the old disk. The long path gradients may be outside this disk. -/
structure Data (μ K t : ℝ) : Prop where
  big : 1 ≤ K
  small : 0 < t
  shorter : ∀ u v, r * dist (f u) (f v) ≤ μ / 2 * dist u v
  angle : ∀ i, cost (w p hr {f (b i)}) (A i) ≤ min 1 (K*t)
  grad : ∀ i, cost (w p hr {f (b i)}) (g i) ≤ K*t*exp (μ * dist (b i) x / 6)
  loop : ∀ i, cost (w p hr {f (b i)}) (A i-g i) ≤ K*t*exp (μ * dist (b i) x / 6)*t

def footprint (m : X →₀ ℕ) := {x} ∪ b '' (m.support : Set X)

def mass (μ : ℝ) (m : X →₀ ℕ) := exp (μ * diam (footprint b x m)) * ‖entry m F‖

variable (H : Data p b x f hr A g μ K t)
include H hm

theorem reduced (m : X →₀ ℕ) :
    exp (r * diam (f '' footprint b x m)) ≤ exp (μ * diam (footprint b x m)/2) := by
  have hp : 0 ≤ μ/2 := by positivity
  have e := shrink hr f (footprint b x m)
    (show ∀ u v, r * dist (f u) (f v) + 0 * dist u v ≤ μ/2 * dist u v by
      simpa using H.shorter) hp
  rw [zero_mul,add_zero] at e
  exact exp_le_exp.mpr (e.trans_eq (by ring))

omit H hm [PseudoMetricSpace Z] [Finite Z] in
lemma lands (m : X →₀ ℕ) (i : Σ _ : X, ℕ) (hi : i ∈ slots m) :
    b i.1 ∈ footprint b x m :=
  Or.inr ⟨i.1,(mem_sigma.mp hi).1,rfl⟩

omit H hm [Finite Z] [PseudoMetricSpace Z] [Finite Y] [PseudoMetricSpace Y] in
lemma anchored (m : X →₀ ℕ) : {f x} ⊆ f '' footprint b x m :=
  Set.singleton_subset_iff.mpr ⟨x,Or.inl rfl,rfl⟩

omit H hm [Finite Z] [PseudoMetricSpace Z] [Finite Y] [PseudoMetricSpace Y] in
lemma hit (m : X →₀ ℕ) :
    ∀ i ∈ slots m, f (b i.1) ∈ f '' footprint b x m :=
  fun i hi => Set.mem_image_of_mem _ (lands b x m i hi)


end
end YMCS.Ward
