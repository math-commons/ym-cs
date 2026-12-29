import LoopTimeCompact
/-!
# Stationarity and continuity on each stratum of coincident physical dates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

variable [f.NeBot] (a : G.HasLimit f l S)
include a

lemma HasLimit.bound (w : Tape ℝ) : ‖S w‖ ≤ 1 :=
  le_of_tendsto (a.all w).norm ((thermal_le a.grows l).mono fun _ h => h w)

lemma HasLimit.one : S [] = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (a.all []) tendsto_const_nhds ?_
  filter_upwards [a.grows.even,a.grows.thermal] with j d b
  exact moment_one _ _ _ d b

lemma HasLimit.perm (h : u.Perm v) : S u = S v :=
  tendsto_nhds_unique_of_eventuallyEq (a.all u) (a.all v)
    (Eventually.of_forall (sample_perm _ _ _ h))

theorem HasLimit.stationary (w : Tape ℝ) (t : ℝ) : S (move t w) = S w := by
  let p := fun j x => G.round j (x+t) - G.round j t
  have q : G.Tracks f p w := by
    intro x _
    have h := a.grows.rounded (fun _ => x.1+t) tendsto_const_nhds
    have k := a.grows.rounded (fun _ => t) tendsto_const_nhds
    simpa only [add_sub_cancel_right] using h.sub k
  refine tendsto_nhds_unique_of_eventuallyEq (a.all _) (a.sample q) (Eventually.of_forall fun j => ?_)
  simp only [thermal,Grid.sample]
  rw [← moment_move _ _ _ (-G.round j t)]
  simp only [p,move,retime_retime,sub_eq_add_neg]

theorem HasLimit.continuity {J : Type} (g : Filter J) (r : J → ℝ → ℝ)
    (h : ∀ x ∈ w, Tendsto (fun j => r j x.1) g (𝓝 x.1)) :
    Tendsto (fun j => S (retime (r j) w)) g (𝓝 (S w)) := by
  have d := a.along (tendsto_fst (g:=g))
  have y := d.vary w (fun j => r j.2) (fun x t => (h x t).comp tendsto_snd)
  rw [Metric.tendsto_nhds]
  intro ε v
  have k := Metric.tendsto_nhds.mp y (ε/2) (half_pos v)
  obtain ⟨U,hU,V,hV,z⟩ := eventually_prod_iff.mp k
  filter_upwards [hV] with i e
  refine lt_of_le_of_lt (le_of_tendsto ((a.all (retime (r i) w)).dist tendsto_const_nhds) ?_)
    (half_lt_self v)
  filter_upwards [hU] with j b
  exact (z b e).le

theorem HasLimit.continuous_at (w : Tape ℝ) :
    ContinuousAt (fun r : ℝ → ℝ => S (retime r w)) id := by
  have h (x) : Tendsto (fun r : ℝ → ℝ => r x) (𝓝 id) (𝓝 x) :=
    (continuous_apply x).tendsto id
  simpa only [ContinuousAt,id_eq,show retime (id : ℝ → ℝ) w = w from retime_id w]
    using a.continuity (w:=w) (𝓝 id) (fun r => r) (fun x _ => h x.1)

end Grid

#print axioms Grid.HasLimit.bound
#print axioms Grid.HasLimit.one
#print axioms Grid.HasLimit.perm
#print axioms Grid.HasLimit.stationary
#print axioms Grid.HasLimit.continuity
#print axioms Grid.HasLimit.continuous_at

end YMCS.Torus.WilsonLoop.Time
