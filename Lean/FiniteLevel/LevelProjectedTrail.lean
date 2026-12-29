import LevelProjectedStep
/-!
# A projected sequence of real guards suffices for the observation estimate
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

structure Passage (B : Schedule) (l : ℕ+) (k j n : ℕ) (s : Shape3) (D : Data)
    (r : ℝ) (J : Laws (site B s j)) where
  raw : Source B k (n+j) s D r
  Q : Laws (site B s (n+j)) → Laws (site B s j)
  channel : Channel l n (betaAt B j) (site B s j) (site B s (n+j)) Q
  H : ℕ → DensitySpace (site B s j)
  first : H 0 = asDensity (Q (clipped k (betaAt B (n+j)) raw.measurable))
  last : H n = asDensity J
  mass : J.mass = D.T n
  steps : ∀ i, i < n → Projected D i (H i) (H (i+1))

theorem Ready.trail (h : Ready g r σ) (hs : faces s ≤ 648) {J : Laws (site g.scheme s j)}
    (p : Passage g.scheme l k j n s D r J)
    (u : C*α 0 = σ*betaAt g.scheme (n+j)) (c : ∀ i, i ≤ n → 0 ≤ C * α i) :
    Trail D (exactLaw l g.scheme s k j n) J α C n := by
  refine ⟨p.mass,p.H,p.last,?_,?_⟩
  · have a := h.2.2.2.2 s hs _ p.raw.window p.raw.measurable p.raw.inside
    have w := p.channel.initial (l:=l) rfl p.raw.measurable a
    rw [p.first,p.raw.absolute,show -4*C*α 0 = -(4*(σ*betaAt g.scheme (n+j))) by rw [← u];ring]
    exact w.trans (le_mul_of_one_le_left ((norm_nonneg _).trans w)
      (Real.one_le_exp_iff.mpr (c 0 (Nat.zero_le _))))
  intro i b
  have w := (p.steps i b).pays
  exact w.trans (le_mul_of_one_le_left ((norm_nonneg _).trans w)
    (Real.one_le_exp_iff.mpr (c i b.le)))

#print axioms Ready.trail

end YMCS.Level
