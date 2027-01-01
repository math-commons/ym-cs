import ParityScalarTarget
/-!
# Conditional comparison on one fixed cube, with controls independent of accuracy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

open Aligned Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}
variable {n : ℕ}

theorem fixed_cube_comparison (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ᶠ n in atTop,
          ∃ (γ D K : ℝ) (p : ℕ) (δ : ℝ), 0 < δ ∧
            pricedWilson S r hL hg ht v P b n ε γ D K p δ := by
  obtain ⟨l,S,r,o,hl,_,d⟩ := fixed_cube_transport ht hg
  exact ⟨l,S,r,o,hl,d⟩

#print axioms fixed_cube_comparison

/-- Earlier joint condition. The library now proves the price part uniformly. -/
def window_estimates (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (g : ℝ)
    (ht : 0 < τ) (v : ℕ+) (P : Controls) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ᶠ n in atTop,
    ∀ (γ D K : ℝ) (p : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings) (r₀ : ℕ),
        t.SharedReadings q ∧ A.priceWindow t γ D K p b n r₀ δ ∧
          |A.freeRemainder t ht q b n r₀| ≤ ε

theorem fixed_cube_limit (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        (window_estimates S r hL g ht v P →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
            let m := separationIndex v l u
            let j := meshIndex l w
            |interactingError m j g hL| < ε ∧ |continuumOdd hL m hg - wilson m j g| < ε) ∧
          ∀ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL)) := by
  obtain ⟨l,S,r,o,hl,f⟩ := fixed_cube_comparison ht hg
  refine ⟨l,S,r,o,hl,?_⟩
  filter_upwards [f] with L a hL
  filter_upwards [a hL] with v d
  obtain ⟨P,y,h⟩ := d
  refine ⟨P,y,fun test => ?_⟩
  have estimates (ε : ℝ) (he : 0 < ε) : ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      let m := separationIndex v l u
      let j := meshIndex l w
      |interactingError m j g hL| < ε ∧ |continuumOdd hL m hg - wilson m j g| < ε := by
    obtain ⟨b,k,c⟩ := ((h _ (half_pos he)).and (test _ (half_pos he))).exists
    obtain ⟨n,⟨γ,D,K,p,δ,hδ,z⟩,e⟩ := (k.and c).exists
    filter_upwards [z,e γ D K p δ hδ] with u z₀ c₀
    filter_upwards [z₀,c₀] with w z₁ c₁
    obtain ⟨A,t,q,r₀,shared,price,size⟩ := c₁
    obtain ⟨u₁,u₂⟩ := z₁.2 A t q shared r₀ price
    have drop (x : ℝ) (a : |x + A.freeRemainder t ht q b n r₀| < ε/2) : |x| < ε := by
      have e := abs_lt.mp a
      have i := abs_le.mp size
      exact abs_lt.mpr ⟨by linarith only [e.1,i.2],by linarith only [e.2,i.1]⟩
    exact ⟨drop _ u₁,drop _ u₂⟩
  refine ⟨estimates,?_⟩
  filter_upwards [estimates _ (reserve_pos hg)] with u w
  apply interacting_signal _ hg hL
  refine (fine_mesh (by omega : 2 ≤ l.val)).frequently (Eventually.frequently ?_)
  exact w.mono (fun _ t => (abs_lt.mp t.1).2.le)

#print axioms fixed_cube_limit

/-- Target in the normalization g = g₃² of this clover pair. -/
def predictedOdd (g : ℝ) := -(3*g)/(32*Real.pi^3)

/-- This lemma separates the two inputs to the numerical answer.
    The first is on actual Gaussian histories, the second on the centered
    lattice multiplier. No signed price estimate is assumed. -/
theorem opposite_limits (a : gaussianComparison S r hL hg ht v P)
    (d : gaussianTest S r hL g ht v P)
    (center : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      |model (separationIndex v l u) g (meshIndex l w) - predictedOdd g| < ε) :
    (∀ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL)) ∧
    (Tendsto (fun u => continuumOdd hL (separationIndex v l u) hg) atTop (𝓝 (predictedOdd g))) ∧
    Tendsto (fun u =>
      let m := separationIndex v l u
      distance L (fraction m)^5 * (mixed hg (geom m hL) (-1)).im) atTop (𝓝 (-predictedOdd g)) := by
  have m := a.match_iff.mpr d
  have c := m.coefficient center
  refine ⟨m.signal.mono (fun _ z => z.2),c,?_⟩
  refine c.neg.congr (fun u => ?_)
  dsimp only [continuumOdd]
  rw [reversal,Complex.neg_im,mul_neg]

#print axioms opposite_limits

end YMCS.Torus.ParityClover.Grid
end
