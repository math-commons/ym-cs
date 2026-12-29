import MovingCompact

/-!
# Continuity of the limiting plane correlations and convergence with moving insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}

lemma physical_continuous (l : ℕ) (p : Fin m → Label)
    (h : ∀ᶠ y in 𝓝 ξ, Clear ⟨p,y⟩ L) :
    ContinuousAt (fun y => physical l ⟨p,y⟩ L) ξ := by
  have a : Tendsto (fun y => location ⟨p,y⟩ L) (𝓝 ξ) (𝓝[separated m] (location ⟨p,ξ⟩ L)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_),h⟩
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tendsto_id i) k).div_const _
  exact ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos p).1
    _ h.self_of_nhds).tendsto.comp a

theorem plane_continuous (s : Scalar l r) (p : Fin m → Label) (h : Function.Injective ξ) :
    ContinuousAt (fun y => plane l ⟨p,y⟩) ξ := by
  obtain ⟨μ,v,t⟩ := neighborhoods s
  obtain ⟨U,H,o,f,_,a⟩ := t p ξ h
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have q : 0 < ε/3 := by positivity
  obtain ⟨n,b⟩ := (a.exhaust v cubes _ q).exists
  have u := o.mem_nhds f
  have k := physical_continuous l p (L:=periods n n n)
    (Filter.eventually_mem_set.mpr u |>.mono fun _ y => (b _ y).1)
  filter_upwards [u,k.eventually (Metric.ball_mem_nhds _ q)] with y g i
  have j := Metric.mem_ball.mp i
  apply lt_of_le_of_lt (dist_triangle _ (view l ⟨p,y⟩ n n n) _)
  have r₁ := (b y g).2
  rw [dist_comm] at r₁
  have r₂ := (dist_triangle (view l ⟨p,y⟩ n n n) (view l ⟨p,ξ⟩ n n n) (plane l ⟨p,ξ⟩)).trans_lt
    (add_lt_add j (b ξ f).2)
  exact (add_lt_add r₁ r₂).trans_le (by linarith)

theorem moving_limit (s : Scalar l r) (p : Fin m → Label) (h : Function.Injective ξ)
    (c : Comparable φ D₀) (w : Tendsto Y₀ φ (𝓝 ξ)) :
    Tendsto (fun i => physical l ⟨p,Y₀ i⟩ (D₀ i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨μ,v,t⟩ := neighborhoods s
  obtain ⟨U,H,o,f,_,a⟩ := t p ξ h
  have d := (plane_continuous s p h).tendsto.comp w
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [w.eventually (o.mem_nhds f),a.exhaust v c _ (half_pos e),
    Metric.tendsto_nhds.mp d _ (half_pos e)] with i j u g
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (u _ j).2 g).trans_le (add_halves ε).le)

#print axioms physical_continuous
#print axioms plane_continuous
#print axioms moving_limit

end YMCS.Marked.InfiniteBox
