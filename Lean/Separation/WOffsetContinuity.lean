import WOffsetSegment
/-! A quantitative local modulus of the separated continuum kernel. -/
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

def spatialBound (θ c x : ℝ) := holderCost θ c * (|x|/c)^exponent θ

set_option maxHeartbeats 850000 in
include F D m d₀ in
theorem Response.holder :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ y : Area, Separated α γ y →
      |fraction y.1-fraction z.1| < c₀ → |fraction y.2-fraction z.2| < c₁ →
      ‖C (τ,y)-C (τ,z)‖ ≤ spatialBound θ c₀ (fraction y.1-fraction z.1) +
        spatialBound θ c₁ (fraction y.2-fraction z.2) := by
  obtain ⟨v,l⟩ := m z
  have h := D.A.prices.samples τ.val
  have a := from_chart D.cube 0 (fun i => (v i).1) D.b.1 d₀.1 l.fst_nhds
  have b := from_chart D.cube 1 (fun i => (v i).2) D.b.1 d₀.2 l.snd_nhds
  obtain ⟨c₀,R₀,p₀,f₀⟩ := D.supports StripFrame.first d₀.1 τ.2 a h
  obtain ⟨c₁,R₁,p₁,f₁⟩ := D.supports StripFrame.second d₀.2 τ.2 b h
  refine ⟨c₀,c₁,p₀,p₁,?_⟩
  intro y r u₀ u₁
  obtain ⟨w,e⟩ := m y
  have a₁ := from_chart D.cube 0 (fun i => (w i).1) D.b.1 r.1 e.fst_nhds
  have b₁ := from_chart D.cube 1 (fun i => (w i).2) D.b.1 r.2 e.snd_nhds
  have x := F.raw_limit (τ:=τ) h d₀ l
  have j := F.raw_limit (τ:=τ) h r e
  have o := F.raw_limit (τ:=τ) (z:=(z.1,y.2)) (v:=fun i => ((v i).1,(w i).2))
    h ⟨d₀.1,r.2⟩ (l.fst_nhds.prodMk_nhds e.snd_nhds)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C (τ,(z.1,y.2))) _).trans (add_le_add ?_ ?_)
  · exact D.segment p₀ f₀ a a₁ u₀ w (by simpa only [first_slot] using o)
      (by simpa only [first_slot,Prod.mk.eta] using j)
  · exact D.segment p₁ f₁ b b₁ u₁ v (by simpa only [second_slot,Prod.mk.eta] using x)
      (by simpa only [second_slot] using o)

#print axioms Response.holder

end YMCS.Torus.WilsonLoop.Time.Separation
