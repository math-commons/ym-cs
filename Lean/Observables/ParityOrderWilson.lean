import ParityFourthReading
import ParityFourthPhase
/-!
# Ordered comparison with the actual Wilson Gaussian coefficient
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


def matchesWilson (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n : ℕ) (ε δ : ℝ) :=
  ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    (traceValues S r hL g ht v P b n u w).Nonempty ∧
    ∀ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
      t.SharedReadings q → A.orderWindow t ht q δ b n →
      let m := separationIndex v l u
      let j := meshIndex l w
      let R := A.gaussianRemainder t ht q b n
      |interactingError m j g hL + R| < ε ∧
        |continuumOdd hL m hg - wilson m j g + R| < ε

theorem traceAccurate.compareWilson (hl : 3 ≤ l.val) (o : Odd l.val) (he : 0 < ε)
    (a : traceAccurate S r hL hg ht v P b n (ε/3)) :
    ∃ δ : ℝ, 0 < δ ∧ matchesWilson S r hL hg ht v P b n ε δ := by
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨δ,c,e⟩ := order_tolerance hl o h₀ S r hL hg ht v P b n
  refine ⟨δ,c,?_⟩
  filter_upwards [a,e] with u f p
  let m := separationIndex v l u
  have k := (target_limit hL m hg).comp (fine_mesh (by omega : 2 ≤ l.val))
  have y := (regulator_limit m g).comp (fine_mesh (by omega : 2 ≤ l.val))
  filter_upwards [f,p,Metric.tendsto_nhds.mp k _ h₀,Metric.tendsto_nhds.mp y _ h₀]
    with w f₀ p₀ b₁ b₂
  refine ⟨f₀.1,?_⟩
  intro A t q h x
  have i := abs_lt.mp (f₀.2 _ ⟨A,t,q,h,rfl⟩)
  have j := abs_lt.mp (p₀ A t q x)
  rw [Real.dist_eq,sub_zero] at b₁ b₂
  change |targetError hL m hg (meshIndex l w) - interactingError m (meshIndex l w) g hL| < ε/3 at b₁
  change |wilson m (meshIndex l w) g - model m g (meshIndex l w)| < ε/3 at b₂
  have d := abs_lt.mp b₁
  have z := abs_lt.mp b₂
  unfold targetError at i d
  dsimp only [m] at d z ⊢
  constructor <;> apply abs_lt.mpr <;> constructor <;>
    linarith only [i.1,i.2,j.1,j.2,d.1,d.2,z.1,z.2]

theorem order_estimate (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ᶠ n in atTop, ∃ δ : ℝ, 0 < δ ∧ matchesWilson S r hL hg ht v P b n ε δ := by
  obtain ⟨l,S,r,o,hl,f⟩ := trace_history ht hg
  refine ⟨l,S,r,o,hl,fun ε he => ?_⟩
  filter_upwards [f (ε/3) (by positivity)] with b h
  filter_upwards [h] with L a hL
  filter_upwards [a hL] with v u
  obtain ⟨P,t,c⟩ := u
  exact ⟨P,t,c.mono (fun _ w => w.compareWilson (by omega) o he)⟩

#print axioms traceAccurate.compareWilson
#print axioms order_estimate
end YMCS.Torus.ParityClover.Grid
end
