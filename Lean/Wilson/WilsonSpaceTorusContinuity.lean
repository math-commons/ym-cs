import WilsonSpaceTorusGroup
/-!
# Strong continuity of the spatial translation representation
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)


include r

theorem probe_dist (p : ℕ) (f g : Window) (s : Date) :
    dist (probes u r (p,f,s)) (probes u r (p,g,s)) = responseDist R p s.val f g := by
  obtain ⟨n,h⟩ := approximate f
  obtain ⟨j,b⟩ := approximate g
  refine tendsto_nhds_unique ((probe_limit u r p s h).dist (probe_limit u r p s b)) ?_
  simp_rw [stock_dist u r _ _ _ s.property]
  exact (u.distance_cont p s.property).continuousAt.tendsto.comp (h.prodMk_nhds b)

theorem probe_cont (p : ℕ) (s : Date) : Continuous (fun f => probes u r (p,f,s)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simp_rw [probe_dist]
  have h := (u.distance_cont p s.property).continuousAt (x:=(f,f))
  have b := h.tendsto.comp ((show Tendsto (id : Window → Window) (𝓝 f) (𝓝 f) from tendsto_id).prodMk_nhds (tendsto_const_nhds (x:=f)))
  simpa only [Function.comp_def,id_eq,responseDist_refl] using b

include m

theorem spatial_orbit (x : Probe) : Continuous (fun v => translation u r m v (probes u r x)) := by
  obtain ⟨p,f,s⟩ := x
  simp_rw [translate]
  exact (probe_cont u r p s).comp (shifted_continuous.comp
    (continuous_id.prodMk (continuous_const (y:=f))))

theorem spatial_span {x : E} (h : x ∈ Submodule.span ℂ (Set.range (probes u r))) :
    Continuous (fun v => translation u r m v x) := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨w,rfl⟩ := hy; exact spatial_orbit u r m w
  | zero => simp only [map_zero]; exact continuous_const
  | add a b _ _ ha hb => simp_rw [map_add]; exact ha.add hb
  | smul α x _ hx => simp_rw [map_smul]; exact continuous_const.smul hx

theorem spatial_strong (x : E) : Continuous (fun v => translation u r m v x) := by
  obtain ⟨y,b,d⟩ := mem_closure_iff_seq_limit.mp (probes_total u r x)
  have e : TendstoUniformly (fun n v => translation u r m v (y n))
      (fun v => translation u r m v x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε h
    filter_upwards [Metric.tendsto_nhds.mp d _ h] with i w
    intro v
    rw [(translation u r m v).isometry.dist_eq,dist_comm]
    exact w
  exact e.continuous (.of_forall (fun i => spatial_span u r m (b i)))

#print axioms probe_dist
#print axioms probe_cont
#print axioms spatial_strong
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
