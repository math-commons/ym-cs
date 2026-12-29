import WilsonMixedJoint
/-!
# Unconditional matrix of mixed Wilson limits at every sufficiently small physical period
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


def squares (l : ℕ+) (M : Shape) (h : ℕ) (w : ℕ → ℝ) (i p : ℕ) :=
  squareAt l M h (w p) i

def JointSquares (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (t θ : ℝ) :=
  ∀ w : ℕ → ℝ, (∀ p, w p ∈ Set.Ioc 0 t) →
    ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ)
      (μ : ℕ → FiniteMeasure Time.Beam.Band), StrictMono φ ∧
      MatrixLimit (lattice l M ∘ φ) (levelβ l β ∘ φ) k
        (fun j => squares l M h w (φ j)) θ W ∧
      ∀ p, Limit l M h β k (w p) θ φ (fun u => (W p p u).re) (μ p)

theorem Setup.mixed (a : Setup l M h β k t θ) : JointSquares l M h β k t θ := by
  intro w c
  have z : MixedData (lattice l M) (levelβ l β) k (squares l M h w) θ atTop :=
    fun p => a.fixed (c p)
  obtain ⟨φ,W,d,v⟩ := z.select a.small
  have y (p : ℕ) : pairLimit l M h β k (w p) θ φ (fun u => (W p p u).re) :=
    ⟨(v.data p).interior (v.samples.diagonal v.data p),v.samples.diagonal v.data p⟩
  choose μ g using fun p => Quadrature.spectral (y p).1
  refine ⟨φ,W,μ,d,v,?_⟩
  intro p
  have r := (y p).L1 a d (c p)
  exact ⟨y p,fun _ u => (y p).actual a (c p) d u,r.1,r.2,g p⟩

theorem mixed_squares (k : ℕ) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (h : ℕ+) (r : ℝ), 0 < r ∧
      ∀ z : ℝ, 0 < z → z ≤ r → JointSquares l (cube h) h.val (10*h.val/z) k t θ := by
  obtain ⟨l,o,e,t,b,c,p⟩ := fixed_level k
  refine ⟨l,o,e,t,b,c,?_⟩
  intro θ v y
  obtain ⟨h,r,w,d⟩ := p θ v y
  exact ⟨h,r,w,fun z j a => (d z j a).mixed⟩

#print axioms squares
#print axioms JointSquares
#print axioms Setup.mixed
#print axioms mixed_squares
end YMCS.Torus.WilsonLoop.Profile
