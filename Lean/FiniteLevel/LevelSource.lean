import LevelChannelInitial
/-!
# Boundary data fixing the initial mass, signed value and observation input
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}


variable {g : Grid A δ k l.val} {D : Data} {C r σ : ℝ} {α : ℕ → ℝ}

structure Source (B : Schedule) (k j : ℕ) (s : Shape3) (D : Data) (r : ℝ) where
  window : Set (Field (site B s j))
  measurable : MeasurableSet window
  inside : small (site B s j) r ⊆ window
  total : D.original = genuine B k j s
  value : D.Z 0 = cut (betaAt B j) k window
  absolute : D.T 0 = mass (betaAt B j) k window

theorem Ready.limit (h : Ready g r σ) (hs : faces s ≤ 648)
    (f : Source g.scheme k j s D r)
    (u : C*α 0 = σ*betaAt g.scheme j) :
    mass (betaAt g.scheme j) k (Set.univ : Set (Field (site g.scheme s j))) ≤ 2 * D.T 0 ∧
      ‖D.original-D.Z 0‖ ≤ exp (-4*C*α 0) * D.T 0 := by
  have a := h.2.2.2.2 s hs j f.window f.measurable f.inside
  rw [f.total,f.value,f.absolute,show -4*C*α 0 = -(4*(σ * betaAt g.scheme j)) by rw [← u];ring]
  exact ⟨a.1,a.2.2⟩

theorem Ready.bare (h : Ready g r σ) (hs : faces s ≤ 648)
    (f : Source g.scheme k j s D r) (E : Set (Field (site g.scheme s j))) :
    mass (betaAt g.scheme j) k E ≤ 2 * D.T 0 := by
  rw [f.absolute]
  apply le_trans _ (h.2.2.2.2 s hs j f.window f.measurable f.inside).1
  unfold mass
  rw [setIntegral_univ]
  exact setIntegral_le_integral (density_integrable _ _).norm (ae_of_all _ fun _ => norm_nonneg _)

#print axioms Ready.limit
#print axioms Ready.bare

end YMCS.Level
