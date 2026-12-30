import WOffsetIntegral
/-! Compact-uniform power-integral error for any two sharp placements. -/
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

variable {L : ℕ → ℕ → ℕ} {p q : ℕ} {C : Date × Area → ℂ} {ρ : ℝ} {z : Area}
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (g : Response M b₀ k L p q α γ C)

include d g

theorem uniform_integral (h : Aperture M b₀ k L θ) (m : RefinesSpace M)
    (r : 0 < ρ) (w : θ*ρ < 1)
    {K : Set Area} (j : IsCompact K) (b : ∀ z ∈ K, Separated α γ z) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v y : Plane.Base (M i), chart _ (v-y) ∈ K →
      IntegrableOn (cost M b₀ k L p q C ρ i v y) (Set.Ioo (0:ℝ) 1) ∧
      (∫ t in Set.Ioo (0:ℝ) 1, cost M b₀ k L p q C ρ i v y t) ≤ ε := by
  let F := fun i (x : Plane.Base (M i) × Plane.Base (M i)) => chart _ (x.1-x.2)
  let G := fun i (x : Plane.Base (M i) × Plane.Base (M i)) =>
    ∫ t in Set.Ioo (0:ℝ) 1, cost M b₀ k L p q C ρ i x.1 x.2 t
  have a : ∀ᶠ i in atTop, ∀ x, F i x ∈ K → G i x ≤ ε := by
    refine sample_uniform F G j ?_ ?_ e
    · intro z _
      obtain ⟨x,l⟩ := m z
      exact ⟨fun i => (x i,0),by simpa only [F,sub_zero] using l⟩
    intro z f x l
    exact moving_integral d g h m r w (b _ f) (v:=fun i => (x i).1) (y:=fun i => (x i).2) l
  filter_upwards [a,cost_major d g h m r] with i l c
  intro v y f
  exact ⟨(show Integrable _ _ from roof_integrable w).mono' (cost_measurable g r i v y)
    (c v y (b _ f)),l (v,y) f⟩

#print axioms uniform_integral

end YMCS.Torus.WilsonLoop.Time.Separation
