import WSignalRecurring
/-!
# One fixed time and one finite list on the whole tail and in every subsequential limit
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

def StableTail (l : ℕ+) (k : ℕ) (h : ℕ+) (θ α z : ℝ) :=
  ∃ (c γ r w ε : ℝ) (S : Finset Index), 0 < c ∧ c < 1/2 ∧ 0 < γ ∧
    0 < r ∧ r < w ∧ 0 < ε ∧ (∀ m ∈ S, Odd (m 0)) ∧
    (∀ᶠ n in atTop, ∃ m ∈ S, regular l k h α z c γ n m) ∧
    ∀ (φ : ℕ → ℕ) (v : ℕ → ℝ) (p : ℕ) (R : Responses),
      StrictMono φ → v p = 10*α →
      TorusLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) k
        (probeLengths l h.val v ∘ φ) θ R →
      (∃ m ∈ S, ∃ᶠ n in atTop, regular l k h α z c γ (φ n) m) ∧
      ∀ m ∈ S, (∃ᶠ n in atTop, regular l k h α z c γ (φ n) m) →
        DirectedMode R p m c c γ r w ε

theorem joint (r : Regime l k h t θ α z) (a : 10*α ∈ Set.Ioc (0:ℝ) t) :
    StableTail l k h θ α z := by
  obtain ⟨c,γ,S,u,v,g,odd,j⟩ := on_tail r a
  let B := ceiling θ c
  have hB : 0 < B := ceiling_pos
  have x := bottom_pos g hB
  have y : 0 < minimum c γ B := minimum_pos g
  refine ⟨c,γ,bottom γ B,top c γ B,minimum c γ B,S,u,v,g,x,top_gt u,y,odd,j,?_⟩
  intro φ w p R q d A
  refine ⟨(frequently_exists_finset S).mp (q.tendsto_atTop.eventually j).frequently,?_⟩
  intro m l₁ f
  have k₀ := recurring A p m u v (odd m l₁) (γ:=γ)
  have z₀ : ActiveMode R p m c c γ := k₀ (f.mono fun i b => by
    simp only [Function.comp_apply,probeLengths,d]
    exact b)
  exact describe A p m (observed A p m u v.le g z₀) x v g y

#print axioms StableTail
#print axioms joint
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
