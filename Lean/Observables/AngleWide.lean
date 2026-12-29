import AngleTriple

/-!
# A uniformly bounded series before normalization
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}

def gaugeSize (l : ℕ+) (μ c : ℝ) :=
  max (treePrice l μ c) (Real.exp (μ*(1/l.val)) * treePrice l μ c)

lemma pieces_cost (hr : 0 ≤ r) (h : r ≤ μ) (ha : 0 < a) (hc : 0 ≤ c)
    (q : Representative B P S μ c) (v : Initial hr a δ B Y)
    (p : 0 < δ) (f : δ * gaugeSize l μ c ≤ a) (e : Edge l M) (j : Index) :
    cost (weight hr e.1) (pieces P Y δ e j) ≤ a := by
  have aux (x : Site (fine l M)) (m : mass l μ e.1 (P x j.2) ≤ gaugeSize l μ c) :
      cost (weight hr e.1) (δ • asSeries M (P x j.2)) ≤ a := by
    rw [scaleCost,abs_of_pos p]
    exact (mul_le_mul_of_nonneg_left ((linear_cost hr h _ _).trans m) p.le).trans f
  unfold pieces triple
  split
  · exact aux _ ((gauge_bound (hr.trans h) B P S q hc _ _).trans (le_max_left _ _))
  split
  · exact pad_cost hr ha v _ _
  exact aux _ ((next_bound (hr.trans h) B P S q hc e _).trans (le_max_right _ _))

def Wide (hr : 0 ≤ r) (δ : ℝ) (B : Branch l M β τ F) (P : Potential l M)
    (W : AnglesAt l M) :=
  (∀ j, cost (weight hr j.1.1) (W j) ≤ 1) ∧
  ∀ᶠ u in 𝓝 (0 : Row M), ∀ j : AngleSlot (fine l M),
    evaluateReal (W j) u = (turn (args B P j.1 (δ • u)) j.2 : ℂ)

theorem wide_series (hr : 0 ≤ r) (h : r ≤ μ) (ha : 0 < a) (w : TurnDisk a)
    (hc : 0 ≤ c) (q : Representative B P S μ c) (v : Initial hr a δ B Y)
    (p : 0 < δ) (f : δ * gaugeSize l μ c ≤ a) : ∃ W, Wide hr δ B P W := by
  have g (j : AngleSlot (fine l M)) := turn_apply hr ha w j.1.1 (pieces P Y δ j.1)
    (pieces_cost hr h ha hc q v p f j.1) j.2
  choose W b t using g
  refine ⟨W,b,?_⟩
  filter_upwards [Propagation.boxes,pieces_read hr v P] with u hu z j
  exact t j u hu _ (z j.1)

theorem common_size (ha : 0 < a) (t₀ Z₀ g : ℝ) (ht : 0 < t₀) :
    ∃ d δ : ℝ, 0 < d ∧ d ≤ 1 ∧ d*Z₀ ≤ a ∧ 0 < δ ∧ δ*g ≤ a ∧ InputDisk δ (t₀*d) := by
  have h (K : ℝ) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x*K ≤ a := by
    have e : Tendsto (fun x : ℝ => x*K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id.mul_const K) (a := (0:ℝ)))
    exact e.eventually (ge_mem_nhds ha)
  have p : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have q : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)
  obtain ⟨d,pd,x,y⟩ := (p.and (q.and (h Z₀))).exists
  obtain ⟨δ,pδ,z,k⟩ := (p.and ((h g).and (input_disk (mul_pos ht pd)))).exists
  exact ⟨d,δ,pd,x,y,pδ,z,k⟩

#print axioms pieces_cost
#print axioms wide_series
#print axioms common_size

end YMCS.Descent.Chart
