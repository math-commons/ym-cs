import ParityFieldBand
/-!
# The interacting comparison with a purely Gaussian residual sum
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


def pricedWilson (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n : ℕ) (ε γ D K : ℝ) (p : ℕ) (δ : ℝ) :=
  ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    (traceValues S r hL g ht v P b n u w).Nonempty ∧
    ∀ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
      t.SharedReadings q → ∀ r₀ : ℕ, A.priceWindow t γ D K p b n r₀ δ →
      let m := separationIndex v l u
      let j := meshIndex l w
      let R := A.freeRemainder t ht q b n r₀
      |interactingError m j g hL + R| < ε ∧
        |continuumOdd hL m hg - wilson m j g + R| < ε

theorem traceAccurate.compareByPrice (hl : 3 ≤ l.val) (o : Odd l.val) (he : 0 < ε)
    (wide : 2 * radialCost S.setup ≤ stop L g v)
    (a : traceAccurate S r hL hg ht v P b n (ε/3)) :
    ∃ (γ D K : ℝ) (p : ℕ) (δ : ℝ), 0 < δ ∧
          pricedWilson S r hL hg ht v P b n ε γ D K p δ := by
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨K,k₀,h⟩ := uniform_lift ht
  obtain ⟨p,kp⟩ := pow_unbounded_of_one_lt (2*K^2) (by norm_num : (1:ℝ)<2)
  obtain ⟨γ,D,s⟩ := Carry.Phase.spatial_exists S.setup ht
  let C := comparisonCost S D K g b n
  have f : Tendsto (fun x : ℝ => C*x) (𝓝[>] 0) (𝓝 0) :=
    by simpa using ((nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |>
      (fun x => (tendsto_id.mono_left x).const_mul C))
  obtain ⟨δ,hδ,e⟩ := ((eventually_mem_nhdsWithin).and
    (f.eventually (gt_mem_nhds h₀))).exists
  refine ⟨γ,D,K,p,δ,hδ,?_⟩
  filter_upwards [a,eventually_ge_atTop b] with u f hu
  let m := separationIndex v l u
  have k := (target_limit hL m hg).comp (fine_mesh (by omega : 2 ≤ l.val))
  have y := (regulator_limit m g).comp (fine_mesh (by omega : 2 ≤ l.val))
  filter_upwards [f,eventually_ge_atTop b,Metric.tendsto_nhds.mp k _ h₀,Metric.tendsto_nhds.mp y _ h₀]
    with w f₀ hw b₁ b₂
  refine ⟨f₀.1,?_⟩
  intro A t q hr r₀ x
  have i := abs_lt.mp (f₀.2 _ ⟨A,t,q,hr,rfl⟩)
  have j := abs_lt.mp ((A.free_band t ht q wide k₀ (h l o hl) s hr kp.le r₀ n δ
    (le_of_lt hδ) hg hu hw x).trans_lt e)
  rw [Real.dist_eq,sub_zero] at b₁ b₂
  change |targetError hL m hg (meshIndex l w) - interactingError m (meshIndex l w) g hL| < ε/3 at b₁
  change |wilson m (meshIndex l w) g - model m g (meshIndex l w)| < ε/3 at b₂
  have d := abs_lt.mp b₁
  have z := abs_lt.mp b₂
  unfold targetError at i d
  dsimp only [m] at d z ⊢
  constructor <;> apply abs_lt.mpr <;> constructor <;>
    linarith only [i.1,i.2,j.1,j.2,d.1,d.2,z.1,z.2]

theorem priced_estimate (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ᶠ n in atTop, ∃ (γ D K : ℝ) (p : ℕ) (δ : ℝ), 0 < δ ∧
          pricedWilson S r hL hg ht v P b n ε γ D K p δ := by
  obtain ⟨l,S,r,o,hl,f⟩ := trace_history ht hg
  refine ⟨l,S,r,o,hl,fun ε he => ?_⟩
  filter_upwards [f (ε/3) (by positivity)] with b h
  filter_upwards [h] with L a hL
  filter_upwards [a hL,(stop_limit hg hL).eventually
    (eventually_ge_atTop (2 * radialCost S.setup))] with v u wide
  obtain ⟨P,t,c⟩ := u
  exact ⟨P,t,c.mono (fun _ w => w.compareByPrice (by omega) o he wide)⟩

theorem pricedWilson.signal {γ D K δ : ℝ} {p : ℕ} (hl : 2 ≤ l.val)
    (a : pricedWilson S r hL hg ht v P b n (reserve g / 2) γ D K p δ)
    (test : ∃ᶠ u in atTop, ∃ᶠ w in atTop,
      ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings) (r₀ : ℕ),
        t.SharedReadings q ∧ A.priceWindow t γ D K p b n r₀ δ ∧
        -(reserve g / 2) ≤ A.freeRemainder t ht q b n r₀) :
    ∃ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL) := by
  refine (test.and_eventually a).mono ?_
  rintro u ⟨h,e⟩
  apply interacting_signal _ hg hL
  refine (fine_mesh hl).frequently ?_
  refine (h.and_eventually e).mono ?_
  rintro w ⟨⟨A,t,q,r₀,y,c,z⟩,_,f⟩
  have j := (abs_lt.mp (f A t q y r₀ c).1).2
  linarith only [j,z]

#print axioms pricedWilson.signal
#print axioms traceAccurate.compareByPrice
#print axioms priced_estimate
end YMCS.Torus.ParityClover.Grid
end
