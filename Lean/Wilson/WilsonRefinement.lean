import WilsonSelection
/-!
# A single refining subsequence for any countable family of nonzero physical square sizes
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

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


def pairLimit (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ)
    (s θ : ℝ) (φ : ℕ → ℕ) (G : ℝ → ℝ) : Prop :=
    Interior θ G ∧
    Represents (span (lattice l M) ∘ φ)
      (curve (lattice l M) (levelβ l β) k (squareAt l M h s) ∘ φ) atTop G

theorem Setup.joint (u : Setup l M h β k t θ) {A : Type*} [Countable A]
    (w : A → ℝ) (c : ∀ a, w a ∈ Set.Ioc 0 t) :
    ∃ (φ : ℕ → ℕ) (G : A → ℝ → ℝ), StrictMono φ ∧
      ∀ a, pairLimit l M h β k (w a) θ φ (G a) := by
  let S := span (lattice l M)
  let v := fun a => curve (lattice l M) (levelβ l β) k (squareAt l M h (w a))
  have o (a : A) := u.fixed (c a)
  obtain ⟨φ,G,y,z⟩ := profiles S v (fun a => (o a).prices)
  exact ⟨φ,G,y,fun a => ⟨((o a).pull y.tendsto_atTop).interior (z a).1,(z a).1⟩⟩

theorem pairLimit.actual {φ : ℕ → ℕ} {G : ℝ → ℝ}
    (u : Setup l M h β k t θ) (g : s ∈ Set.Ioc 0 t) (d : StrictMono φ)
    (p : pairLimit l M h β k s θ φ G) {q : ℝ} (v : q ∈ Set.Ioo 0 1)
    (x : ℕ → ℤ) (r : Near (span (lattice l M) ∘ φ) atTop x q) :
    Tendsto (fun i => normalized (levelβ l β (φ i)) k (squareAt l M h s (φ i)) (x i))
      atTop (𝓝 (G q : ℂ)) :=
  ((u.fixed g).pull d.tendsto_atTop).actual p.2 v r

#print axioms pairLimit
#print axioms Setup.joint
#print axioms pairLimit.actual
end YMCS.Torus.WilsonLoop.Profile
