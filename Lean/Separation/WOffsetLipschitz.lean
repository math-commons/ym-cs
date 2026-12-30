import WOffsetContinuity
/-! Time regularity at a separated position, with a common local constant for all separated positions. -/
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
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t r₀ c : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)} {R : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {p q : ℕ} {C : Date × Area → ℂ}
    (F : Response M b₀ k L p q α γ C)
    (D : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (m : RefinesSpace M) (τ : Date) {z : Area} (d₀ : Separated α γ z)

include F D m d₀ in
theorem Response.lipschitz :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ σ : Date, |σ.val-τ.val| < c₀ →
      ∀ y : Area, Separated α γ y →
      ‖C (τ,y)-C (σ,y)‖ ≤ 4*modulus θ c₀ * (|σ.val-τ.val|/c₀) := by
  obtain ⟨v,l⟩ := m z
  have h := D.A.prices.samples τ.val
  have a := from_chart D.cube 0 (fun i => (v i).1) D.b.1 d₀.1 l.fst_nhds
  obtain ⟨c₀,R₀,p₀,f₀⟩ := D.supports StripFrame.first d₀.1 τ.2 a h
  refine ⟨c₀,p₀,?_⟩
  intro σ g y e
  have j := D.A.prices.samples σ.val
  obtain ⟨w,r⟩ := m y
  have x := F.raw_limit (τ:=τ) h e r
  have o := F.raw_limit (τ:=σ) j e r
  have q := D.time_price p₀ f₀ j h g w
  have s := (travel_limit h j c₀).const_mul (4*modulus θ c₀)
  have b := le_of_tendsto_of_tendsto (x.sub o).norm s q
  rwa [add_sub_add_right_eq_sub] at b

#print axioms Response.lipschitz

end YMCS.Torus.WilsonLoop.Time.Separation
