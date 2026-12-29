import PriceSameness
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

abbrev Input := {x : ℝ // 0 < x} × Shape
def barePeriods (x : Input) : ℝ × Period := (x.1.val,sides x.1.val x.2)
def excess (g : ℝ) (k : ℤ) (x : Input) :=
  extra (bare k (beta g x.1.val)) x.2

def TrueLimit (g : ℝ) (k : ℤ) (f : Period → ℝ) :=
  ∀ L ∈ sizes, Tendsto (excess g k) (approach barePeriods L) (𝓝 (f L))

set_option maxHeartbeats 800000 in
theorem UniquePrices.true_limit (u : UniquePrices g k) (s : CanonicalPrices k)
    (p : 0 < g) (v : Candidate g k f) : TrueLimit g k f := by
  intro L h
  letI : (approach barePeriods L).IsCountablyGenerated := by unfold approach; infer_instance
  apply Metric.tendsto_nhds.mpr
  intro ε t
  by_contra bad
  obtain ⟨r,b,e⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  have d : Tendsto (barePeriods ∘ r) atTop (𝓝 (0,L)) := tendsto_comap_iff.mp b
  have q : Tendsto (fun i => (r i).1.val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.fst_nhds,Eventually.of_forall fun i => (r i).1.property⟩
  obtain ⟨φ,y,m,z,c,_⟩ := s _ p _ (fun i => (r i).1.property) q
  have w : Candidate g k y :=
    ⟨z,_,(fun i => (r (φ i)).1.property),q.comp m.tendsto_atTop,c⟩
  let a := fun i => (r (φ i)).1.val
  have j : Tendsto (fun i => (i,(r (φ i)).2)) atTop (boxes a L) :=
    tendsto_comap_iff.mpr (d.comp m.tendsto_atTop)
  have k₁ : Tendsto (fun i => excess g k (r (φ i))) atTop (𝓝 (f L)) := by
    rw [u _ _ v w h]
    have et := (c.2 L h).2.comp j
    simpa only [Function.comp_def,delivered,ShortTrace.normalized,truePrice,excess,extra,bare] using et
  obtain ⟨i,g⟩ := (Metric.tendsto_nhds.mp k₁ _ t).exists
  exact e (φ i) g

end
end YMCS.Torus.ObservationGrid
