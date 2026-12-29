import LatticeSharpRate

/-!
# Uniform bare transfer estimates at any strict scalar subrate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {U V W z : ℝ}
variable {δ σ ρ z₀ : ℝ}

open YMCS.Marked.InfiniteBox.Discrete (width_tracks)

def GridRate (l : ℕ) (R σ : ℝ) :=
  ∃ δ > 0, ∀ q : Mesh 1, q.a < δ →
    ∀ x y : ℕ, R ≤ q.a*x → R ≤ q.a*y → ∀ j : ℕ,
      unitWeight (bareList l (beta 1 q.a) x y) (j+1) ≤ exp (-σ*q.a)

theorem StrictStart.grid (h : StrictStart P L (ρ*L)) (f : Replicas.Profile l P)
    (g : σ < ρ) : GridRate l (2*L) σ := by
  let t (q : Mesh 1) := width (Discrete.initial id L q)
  have w : Tendsto (fun q : Mesh 1 => q.a) (comap Mesh.a (𝓝 0)) (𝓝 0) := tendsto_comap
  have u : Tendsto (fun q : Mesh 1 => q.a*t q) (comap Mesh.a (𝓝 0)) (𝓝 L) :=
    width_tracks (G:=id) w h.1
  have b := h.begin_at f w (N:=t) u
  have y := eventually_comap.mp (b.and ((u.eventually (gt_mem_nhds
    (show L < 2*L by linarith [h.1]))).and ((u.const_mul σ).eventually
      (gt_mem_nhds (mul_lt_mul_of_pos_right g h.1)))))
  obtain ⟨δ,d,z⟩ := Metric.eventually_nhds_iff.mp y
  refine ⟨δ,d,fun q a x y m n j => ?_⟩
  obtain ⟨r,o,e⟩ := z (by simpa only [Real.dist_eq,sub_zero,abs_of_pos q.pos] using a :
    dist q.a 0 < δ) q rfl
  have p : 0 < (t q:ℝ) := by exact_mod_cast (by have := r.2.1;omega : 0 < t q)
  have c : t q ≤ x := by exact_mod_cast (mul_le_mul_iff_right₀ q.pos).mp ((le_of_lt o).trans m)
  have k : t q ≤ y := by exact_mod_cast (mul_le_mul_iff_right₀ q.pos).mp ((le_of_lt o).trans n)
  refine (r.gap c k j).trans (exp_le_exp.mpr ((div_le_iff₀ p).mpr ?_))
  change σ*(q.a*t q) < ρ*L at e
  linarith

#print axioms StrictStart.grid

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
