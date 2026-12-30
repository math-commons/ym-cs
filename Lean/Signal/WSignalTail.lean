import WSignalGridTest
/-!
# The same finite set and decrease threshold work throughout the refinement tail
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Time.Separation
variable {N : Shape} {k a : ℕ} {β θ γ c δ : ℝ} {u : ℤ}
  (p : Priced N β k a θ)
variable {l : ℕ+} {h : ℕ+} {t α z : ℝ} {S : Finset Index}

def regular (l : ℕ+) (k : ℕ) (h : ℕ+) (α z c γ : ℝ) (n : ℕ) (m : Index) :=
  early (Mesh l h n) (ScaleAt l h z n) k (side l h.val (10*α) n) c γ m

theorem on_tail (r : Regime l k h t θ α z) (a : 10*α ∈ Set.Ioc (0:ℝ) t) :
    ∃ (c γ : ℝ) (S : Finset Index), 0 < c ∧ c < 1/2 ∧ 0 < γ ∧
      (∀ m ∈ S, Odd (m 0)) ∧ ∀ᶠ n in atTop, ∃ m ∈ S, regular l k h α z c γ n m := by
  obtain ⟨δ,A,B,f,d,l₀,y,s,g,u⟩ := r.2
  have w : 0 < A := by linarith
  obtain ⟨S,γ,v⟩ := odd_band (localTest f) (contrast_bound f) θ (sq_pos_of_pos d)
    (by nlinarith) (show 0 < A^2*f.mass^2/8 by positivity)
  refine ⟨δ^2,γ,S,sq_pos_of_pos d,by nlinarith,v.1,v.2.1,?_⟩
  have price : OpenData (Mesh l h) (ScaleAt l h z) k
      (fun i => boxSquare (Mesh l h i) (side l h.val (10*α) i)) θ atTop := r.1.fixed a
  have t := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp price.prices.grows).eventually
    (eventually_ge_atTop (1/δ^2))
  have refineSpace : RefinesSpace (Mesh l h) := space_mesh r.1.scale strictMono_id
  have b := (f.mass_limit refineSpace).eventually (lt_mem_nhds (half_lt_self g))
  filter_upwards [u,t,b,priced_later price] with n w h₀ r₀ p
  have j : 1 ≤ δ^2*(Mesh l h n 2).val := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ^2)).mp h₀
  exact grid_test p d l₀ y s g v j r₀ (w ((half_pos g).trans r₀))

#print axioms regular
#print axioms on_tail
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
