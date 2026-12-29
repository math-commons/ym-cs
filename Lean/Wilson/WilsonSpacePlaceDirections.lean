import WilsonSpacePlaceBudget
/-!
# Tightness in the two spatial directions controls both signs and arbitrary windings
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}


def offset (N : Shape) (m n : ℤ) : Plane.Base N :=
  m • ((1,0) : Plane.Base N) + n • ((0,1) : Plane.Base N)

def closeSpace (N : ℕ → Shape) (v : ∀ i, Plane.Base (N i)) :=
  ∃ m n : ℕ → ℤ, (∀ i, v i = offset (N i) (m i) (n i)) ∧
    Tendsto (fun i => (m i:ℝ)/(N i 0).val) atTop (𝓝 0) ∧
    Tendsto (fun i => (n i:ℝ)/(N i 1).val) atTop (𝓝 0)

def spatialTight (N : ℕ → Shape) (K : ∀ i, Plane.Base (N i) → ℂ) :=
  Tight K (fun _ => (1,0)) (fun i => (N i 0).val) ∧
    Tight K (fun _ => (0,1)) (fun i => (N i 1).val)

theorem displacement_limit {K : ∀ i, Plane.Base (N i) → ℂ} {v : ∀ i, Plane.Base (N i)}
    (w : BoundedPower K) (h : spatialTight N K) (d : closeSpace N v) :
    Tendsto (fun i => loss (K i) (v i)) atTop (𝓝 0) := by
  obtain ⟨m,n,e,g,r⟩ := d
  have u := (h.1.vanish w (fun i => Nat.cast_pos.mpr (N i 0).pos) g).add
    (h.2.vanish w (fun i => Nat.cast_pos.mpr (N i 1).pos) r)
  rw [zero_add] at u
  refine squeeze_zero' (w.pos.mono (fun _ a => (loss_bounds a _).1)) ?_ u
  filter_upwards [w.pos] with i z
  rw [e i]
  exact (loss_bounds z _).2.trans (mileage_add z _ _)

#print axioms offset
#print axioms closeSpace
#print axioms spatialTight
#print axioms displacement_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
