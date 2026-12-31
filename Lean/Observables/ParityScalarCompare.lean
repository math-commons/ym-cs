import ParityScalarCube
/-!
# Approximation by the centered Chern–Simons response minus a Gaussian remainder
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

/-- Actual Gaussian remainders, with the common choice of logarithms and cores. -/
def omittedValues (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (g : ℝ)
    (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n k u w : ℕ) : Set ℝ :=
  {x | ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
    t.SharedReadings q ∧ x = A.freeRemainder t ht q b n k}

def oddDifference (hL : 0 < L) (hg : 0 < g) (v l : ℕ+) (u w : ℕ) :=
  let m := separationIndex v l u
  continuumOdd hL m hg - model m g (meshIndex l w)

/-- The signed comparison uses every allowed shared history. The same scheme
    works for all accuracies on a fixed cube and a fixed stopping grid. -/
def gaussianComparison (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (ht : 0 < τ) (v : ℕ+) (P : Controls) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop,
    ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    let V := omittedValues S r hL g ht v P b n k u w
    V.Nonempty ∧ ∀ R ∈ V, |oddDifference hL hg v l u w + R| < ε

theorem pricedWilson.centered {γ D K δ : ℝ} {p : ℕ} (hδ : 0 < δ)
    (he : 0 < ε) (a : pricedWilson S r hL hg ht v P b n (ε/2) γ D K p δ) :
    ∀ᶠ k in atTop, ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      let V := omittedValues S r hL g ht v P b n k u w
      V.Nonempty ∧ ∀ R ∈ V, |oddDifference hL hg v l u w + R| < ε := by
  filter_upwards [price_window γ D K p n r hL hg v b hδ] with k pay
  filter_upwards [pay,a] with u hk hu
  let m := separationIndex v l u
  have e := (regulator_limit m g).comp (fine_mesh r.block)
  filter_upwards [hu,eventually_ge_atTop (b+n+k),Metric.tendsto_nhds.mp e _ (half_pos he)]
    with w hw large approx
  rw [Real.dist_eq,sub_zero] at approx
  change |wilson m (meshIndex l w) g - model m g (meshIndex l w)| < ε/2 at approx
  constructor
  · obtain ⟨_,A,t,q,s,_⟩ := hw.1
    exact ⟨_,A,t,q,s,rfl⟩
  rintro R ⟨A,t,q,s,rfl⟩
  have d := (hw.2 A t q s k (hk w large A t)).2
  change |continuumOdd hL m hg - model m g (meshIndex l w) + _| < ε
  rw [(show ∀ a b c d : ℝ, a - b + c = a - d + c + (d-b) by intros; ring) _ _ _ (wilson m (meshIndex l w) g),
    ← add_halves ε]
  exact (abs_add_le _ _).trans_lt (add_lt_add d approx)

theorem fixed_cube_gaussian (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ CurlBounds S ht g A c C) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ gaussianComparison S r hL hg ht v P := by
  obtain ⟨l,S,r,o,hl,c,d⟩ := fixed_cube_transport ht hg
  refine ⟨l,S,r,o,hl,c,?_⟩
  filter_upwards [d] with L a hL
  filter_upwards [a hL] with v f
  obtain ⟨P,y,h⟩ := f
  refine ⟨P,y,fun ε he => ?_⟩
  filter_upwards [h _ (half_pos he)] with b d
  filter_upwards [d] with n a
  obtain ⟨γ,D,K,p,δ,hδ,e⟩ := a
  exact e.centered hδ he

#print axioms pricedWilson.centered
#print axioms fixed_cube_gaussian
end YMCS.Torus.ParityClover.Grid
end
