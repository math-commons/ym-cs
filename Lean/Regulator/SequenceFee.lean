import SequenceFollow
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

def logTrace (g : ℝ) (k : ℤ) (r : Mesh R) := |log (partition g k r).re|

lemma CompactPrices.log_cluster (p : CompactPrices k) (hR : 0 < R) (hg : 0 < g)
    (h : L ∈ sizes) {r : ℕ → Mesh R} (t : Tendsto (thermalNode ∘ r) atTop (𝓝 (0,L))) :
    ∃ (φ : ℕ → ℕ) (z : ℝ), StrictMono φ ∧
      Tendsto (logTrace g k ∘ r ∘ φ) atTop (𝓝 z) := by
  obtain ⟨φ,z,i,b,w⟩ := p.cluster hR hg h t
  have x : Tendsto (fun n => (partition g k (r (φ n))).re) atTop (𝓝 z) :=
    Complex.continuous_re.continuousAt.tendsto.comp w
  exact ⟨φ,_,i,(x.log b.ne').abs⟩

lemma CompactPrices.bounded (p : CompactPrices k) (hR : 0 < R) (hg : 0 < g)
    (h : L ∈ sizes) :
    ∃ C : ℝ, ∀ᶠ r in approach (thermalNode (R := R)) L, logTrace g k r ≤ C := by
  by_contra! e
  have b (n : ℕ) : ∃ r : Mesh R, dist (thermalNode r) (0,L) < 1/((n:ℝ)+1) ∧
      (n:ℝ) < logTrace g k r := by
    have u : Tendsto thermalNode (approach (thermalNode (R := R)) L) (𝓝 (0,L)) :=
      tendsto_comap
    exact ((e (n:ℝ)).and_eventually (Metric.tendsto_nhds.mp u (1/((n:ℝ)+1))
      (by positivity))).exists.imp (fun _ h => h.symm)
  choose r t v using b
  have z := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun i => dist_nonneg) (fun i => (t i).le)
  obtain ⟨φ,y,i,w⟩ := p.log_cluster hR hg h (r := r) (tendsto_iff_dist_tendsto_zero.mpr z)
  have q := (tendsto_natCast_atTop_atTop.comp i.tendsto_atTop).eventually (eventually_gt_atTop (y+1))
  obtain ⟨j,x,d⟩ := (q.and (w.eventually (gt_mem_nhds (lt_add_one y)))).exists
  exact (not_lt.mpr ((v _).le.trans d.le)) x

end
end YMCS.Torus.ObservationGrid
