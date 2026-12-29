import LevelChannelCut
/-!
# All observation stops inherit the microscopic absolute cutoff error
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


variable {Q : Laws (site B s (n+j)) → Laws (site B s j)}
variable {W : Set (Field (site B s (n+j)))} {σ r : ℝ}

theorem Channel.initial (e : B.ell = l.val)
    (c : Channel l n (betaAt B j) (site B s j) (site B s (n+j)) Q)
    (w : MeasurableSet W) (a : Captured (betaAt B (n+j)) k y W) :
    ‖asDensity (exactLaw l B s k j n) -
      asDensity (Q (clipped k (betaAt B (n+j)) w))‖ ≤
        exp (-y) * mass (betaAt B (n+j)) k W := by
  have v := c.run k
  rw [beta_grid e] at v
  rw [exactLaw,← v]
  exact (c.shrinks _ _).trans ((clipped_loss _ _ w).le.trans a.2.1)

theorem Ready.observed {g : Grid A δ k l.val} (h : Ready g r σ)
    (s : Shape3) (hs : faces s ≤ 648) (j n : ℕ)
    {W : Set (Field (site g.scheme s (n+j)))} (w : MeasurableSet W)
    (z : small (site g.scheme s (n+j)) r ⊆ W) :
    ∃ Q, Channel l n (betaAt g.scheme j) (site g.scheme s j) (site g.scheme s (n+j)) Q ∧
      ‖asDensity (exactLaw l g.scheme s k j n) -
        asDensity (Q (clipped k (betaAt g.scheme (n+j)) w))‖ ≤
      exp (-(4*(σ*betaAt g.scheme (n+j)))) * mass (betaAt g.scheme (n+j)) k W := by
  obtain ⟨Q,c⟩ := actual_channel (l:=l) (B:=g.scheme) rfl j n s
  exact ⟨Q,c,c.initial rfl w (h.2.2.2.2 s hs _ W w z)⟩

#print axioms Channel.initial
#print axioms Ready.observed

end YMCS.Level
