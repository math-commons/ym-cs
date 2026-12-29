import TimeSupport

/-!
# Each convex summand of a smooth function is differentiable
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

lemma split_slope (f g : ℝ → ℝ) (t u : ℝ) :
    slope (fun s => f s + g s) t u = slope f t u + slope g t u := by
  simp only [slope_def_field]
  ring

lemma Supports.smooth (b : Supports f t x) (c : Supports g t y) (p : 0 < t)
    (d : HasDerivAt (fun s => f s + g s) z t) : HasDerivAt f x t := by
  obtain ⟨l,r⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp d
  have k : ∀ᶠ u in 𝓝[<] t, 0 < u ∧ u < t :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds p)).and self_mem_nhdsWithin
  have j : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
  have e : z = x+y := by
    apply le_antisymm
    · apply le_of_tendsto l
      filter_upwards [k] with u h
      rw [split_slope]
      exact add_le_add (b.1 u h.1 h.2) (c.1 u h.1 h.2)
    apply ge_of_tendsto r
    filter_upwards [j] with u h
    rw [split_slope]
    exact add_le_add (b.2 u h) (c.2 u h)
  have v := l.sub_const y
  have w := r.sub_const y
  rw [e,add_sub_cancel_right] at v w
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v tendsto_const_nhds
    · filter_upwards [k] with u h
      rw [split_slope]
      linarith only [c.1 u h.1 h.2]
    exact k.mono fun u h => b.1 u h.1 h.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
  · exact j.mono fun u h => b.2 u h
  filter_upwards [j] with u h
  rw [split_slope]
  linarith only [c.2 u h]

lemma split_diff (b : Ordered f) (c : Ordered g) (d : Smooth (fun s => f s + g s))
    (t) (p : 0 < t) : DifferentiableAt ℝ f t := by
  obtain ⟨_,v⟩ := b.support p
  obtain ⟨_,w⟩ := c.support p
  exact (v.smooth w p (d.diff t p).hasDerivAt).differentiableAt

#print axioms split_slope
#print axioms Supports.smooth
#print axioms split_diff

end YMCS.Marked.Stress.Time
