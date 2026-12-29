import WilsonRidgeMatrix
/-!
# Interior sampling in the shifted Gram matrix with variable box and field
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

variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, Spatial (N₁ i)}
    {A : Type} [Fintype A] {G : ℝ → ℝ}

def span (N : I → Shape) (i : I) := (N i 2).val

def curve (N : I → Shape) (b : I → ℝ) (k : ℕ) (C : ∀ i, Spatial (N i)) (i : I) :=
  normAt (b i) k (C i)

structure OpenData (N : I → Shape) (b : I → ℝ) (k : ℕ) (C : ∀ i, Spatial (N i))
    (θ : ℝ) (f : Filter I) : Prop where
  prices : Ready θ (span N) (curve N b k C) f
  legal : ∀ᶠ i in f, EvenBox (N i) ∧ 1 ≤ b i ∧ shapeMean (b i) k (C i).toContour ≠ 0

lemma OpenData.pull (u : OpenData N₁ b k C θ f) (w : Tendsto φ g f) :
    OpenData (N₁ ∘ φ) (b ∘ φ) k (fun j => C (φ j)) θ g :=
  ⟨u.prices.pull w,w.eventually u.legal⟩

lemma Near.plus (a : Near S f x t) (b : Near S f y s) :
    Near S f (fun i => x i + y i) (t+s) := by
  unfold Near
  simp only [Int.cast_add,add_div]
  exact Tendsto.add a b

lemma Ready.early (p : Ready θ S v f) (h : t ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∀ᶠ i in f, 0 ≤ slotAt S t i ∧ slotAt S t i + slotAt S t i < S i := by
  have a := p.samples t
  have j : t+t ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> linarith only [h.1,h.2]
  filter_upwards [p.allowed (a.plus a) j] with i k
  omega

theorem OpenData.actual (u : OpenData N₁ b k C θ f)
    (p : Represents (span N₁) (curve N₁ b k C) f G)
    (h : t ∈ Set.Ioo (0:ℝ) 1) (j : Near (span N₁) f x t) :
    Tendsto (fun i => normalized (b i) k (C i) (x i)) f (𝓝 (G t : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (p t h _ j)).congr' ?_
  filter_upwards [u.legal,u.prices.allowed j h] with i w q
  exact (normAt_eq (C i) w.1 w.2.1 q.1.le q.2).symm

#print axioms OpenData
#print axioms OpenData.pull
#print axioms Near.plus
#print axioms Ready.early
#print axioms OpenData.actual
end YMCS.Torus.WilsonLoop.Profile
