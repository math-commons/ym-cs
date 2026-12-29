import WilsonMixedIntegral
/-!
# Common convergence, joint positivity and dense time sampling for countable Wilson families
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}
    (h : MixedData N₁ b k C θ atTop)


structure MatrixLimit (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (θ : ℝ) (W : ℕ → ℕ → ℝ → ℂ) : Prop where
  data : MixedData N b k C θ atTop
  samples : AllMixed N b k C atTop W
  pos : JointPositive W
  cont : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)
  bound : ∀ p q, ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖W p q t‖ ≤ envelope θ t
  turn : ∀ p q, ∀ t ∈ Set.Ioo (0:ℝ) 1, W p q (1-t) = W q p t
  hermitian : ∀ p q, ∀ t ∈ Set.Ioo (0:ℝ) 1, W q p t = conj (W p q t)
  integrable : ∀ p q, IntegrableOn (W p q) (Set.Ioo 0 1)
  contact : ∀ p q, Tendsto (fun i => ∫ t in Set.Ioo (0:ℝ) 1,
      ‖mixedStep (span N i) (mix N b k C p q i) t - W p q t‖) atTop (𝓝 0)

include h in
theorem MixedData.select (lt : θ < 1) :
    ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧
      MatrixLimit (N₁ ∘ φ) (b ∘ φ) k (fun j => C (φ j)) θ W := by
  obtain ⟨φ,d,v⟩ := h.rationals
  have y := h.pull d.tendsto_atTop
  choose W e using fun p q => y.extend (p:=p) (q:=q) (v p q)
  have r : AllMixed (N₁ ∘ φ) (b ∘ φ) k (fun j => C (φ j)) atTop W := e
  exact ⟨φ,W,d,y,r,r.centered y,r.continuous y,fun _ _ _ => r.dominate y _ _,
    fun _ _ _ => r.turn y _ _,fun _ _ _ => r.hermitian y _ _,
    fun _ _ => r.integrable y _ _ lt,fun _ _ => r.strong y _ _ lt⟩

#print axioms MatrixLimit
#print axioms MixedData.select
end YMCS.Torus.WilsonLoop.Profile
