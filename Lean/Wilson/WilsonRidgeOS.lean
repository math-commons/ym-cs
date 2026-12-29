import WilsonRidgeFamily
/-!
# Connected reflection positivity of the continuum two-point profile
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

variable {θ δ t s : ℝ} {I J : Type} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, Spatial (N₁ i)}
    {A : Type} [Fintype A] {G : ℝ → ℝ}

def Centered (G : ℝ → ℝ) :=
    ∀ {A : Type} [Fintype A] (t : A → ℝ), (∀ a, t a ∈ Set.Ioo 0 (1/2)) →
      YMCS.Marked.LinkRP.formPositive (fun i j => (G (t i+t j):ℂ) - 1)

theorem OpenData.centered [NeBot f] (u : OpenData N₁ b k C θ f)
    (p : Represents (span N₁) (curve N₁ b k C) f G) : Centered G := by
  intro A _ z h
  let y := fun i j => slotAt (span N₁) (z j) i
  have t : ∀ᶠ i in f, ∀ j, 0 ≤ y i j ∧ y i j + y i j < (N₁ i 2).val :=
    eventually_all.mpr fun j => u.prices.early (h j)
  refine Time.Grid.closed_form (f:=f)
    (A:=fun i a c => normalized (b i) k (C i) (y i a+y i c) - 1) ?_ ?_
  · filter_upwards [t,u.legal] with i r g
    exact centered_profile (C i) g.1 g.2.1 (y i) r g.2.2
  intro a c
  have g : z a+z c ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨add_pos (h a).1 (h c).1,by linarith only [(h a).2,(h c).2]⟩
  exact (u.actual p g ((u.prices.samples _).plus (u.prices.samples _))).sub_const _

structure Interior (θ : ℝ) (G : ℝ → ℝ) : Prop where
  continuous : ContinuousOn G (Set.Ioo 0 1)
  bounds : ∀ t ∈ Set.Ioo (0:ℝ) 1, 1 ≤ G t ∧ G t ≤ modulus θ (pad t)
  turn : ∀ t ∈ Set.Ioo (0:ℝ) 1, G (1-t) = G t
  centered : Centered G

theorem OpenData.interior [NeBot f] (u : OpenData N₁ b k C θ f)
    (p : Represents (span N₁) (curve N₁ b k C) f G) : Interior θ G :=
  ⟨p.continuous u.prices,fun _ h => p.bounds u.prices h,fun _ h => p.turn u.prices h,
    u.centered p⟩

#print axioms Centered
#print axioms OpenData.centered
#print axioms Interior
#print axioms OpenData.interior
end YMCS.Torus.WilsonLoop.Profile
