import LoopTimeSplitDates
/-!
# Uniform convergence within fixed coincidence strata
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

open scoped NNReal InnerProductSpace
open UnitTime

variable {ι : Type}

lemma extend_move {d : ι → ℝ} (e : Function.Injective d) (Y : Tape ι) (u : ι → ℝ) :
    retime (Function.extend d u id) (retime d Y) = retime u Y := by
  simp only [retime_retime,e.extend_apply]

lemma extend_limit {d : ι → ℝ} (e : Function.Injective d)
    {u : I → ι → ℝ} (h : Tendsto u f (𝓝 d)) :
    Tendsto (fun j => Function.extend d (u j) id) f (𝓝 id) := by
  rw [tendsto_pi_nhds]
  intro t
  by_cases k : ∃ x, d x = t
  · obtain ⟨x,rfl⟩ := k
    simp only [e.extend_apply,id_eq]
    exact tendsto_pi_nhds.mp h x
  simpa only [Function.extend_apply' _ _ t k] using
    (tendsto_const_nhds : Tendsto (fun _ : I => id t) f (𝓝 (id t)))

lemma HasLimit.stratum (a : G.HasLimit f l S)
    {d : ι → ℝ} (e : Function.Injective d) (Y : Tape ι)
    {u : I → ι → ℝ} (h : Tendsto u f (𝓝 d)) :
    Tendsto (fun j => G.thermal l (retime (u j) Y) j) f (𝓝 (S (retime d Y))) := by
  have k := tendsto_pi_nhds.mp (extend_limit e h)
  simpa only [extend_move e] using
    a.vary (retime d Y) (fun j => Function.extend d (u j) id) (fun x _ => k x.1)

lemma HasLimit.stratum_continuous [f.NeBot] (a : G.HasLimit f l S)
    {d : ι → ℝ} (e : Function.Injective d) (Y : Tape ι) :
    ContinuousAt (fun t => S (retime t Y)) d := by
  have u := a.continuous_at (retime d Y)
  have k : Tendsto (fun t => Function.extend d t id) (𝓝 d) (𝓝 id) :=
    extend_limit e tendsto_id
  have s : retime id (retime d Y) = retime d Y := retime_id _
  simpa only [ContinuousAt,Function.comp_def,extend_move e,s] using u.tendsto.comp k

theorem HasLimit.stratum_uniform [f.NeBot] (a : G.HasLimit f l S) (Y : Tape ι)
    {K : Set (ι → ℝ)} (b : IsCompact K) (z : ∀ t ∈ K, Function.Injective t) :
    TendstoUniformlyOn (fun j t => G.thermal l (retime t Y) j)
      (fun t => S (retime t Y)) f K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact b,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t x
  have h : (G.along Prod.fst).HasLimit (f ×ˢ 𝓝[K] t) l S := a.along tendsto_fst
  have d : Tendsto Prod.snd (f ×ˢ 𝓝[K] t) (𝓝 t) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have p := (a.stratum_continuous (z t x) Y).tendsto.comp d
  exact (p.prodMk_nhds (h.stratum (z t x) Y d)).mono_right (nhds_le_uniformity _)

end Grid

#print axioms Grid.extend_move
#print axioms Grid.extend_limit
#print axioms Grid.HasLimit.stratum
#print axioms Grid.HasLimit.stratum_continuous
#print axioms Grid.HasLimit.stratum_uniform

end YMCS.Torus.WilsonLoop.Time
