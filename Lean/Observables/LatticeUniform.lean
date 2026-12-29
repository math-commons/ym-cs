import LatticeSpectrum

/-!
# A common physical transfer rate on every sufficiently large rectangle at all fine spacings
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

open YMCS.Marked.InfiniteBox.Discrete (width_tracks)

theorem Ready.physical (h : Ready β k t) (p : 0 < R) (u : q.a*t ≤ R)
    (a : R ≤ q.a*x) (b : R ≤ q.a*y) (j : ℕ) :
    unitWeight (bareList k β x y) (j+1) ≤ exp (-q.a/R) := by
  have d : (0:ℝ) < t := by exact_mod_cast (by have := h.2.1; omega : 0 < t)
  have e : t ≤ x := by exact_mod_cast (mul_le_mul_iff_right₀ q.pos).mp (u.trans a)
  have f : t ≤ y := by exact_mod_cast (mul_le_mul_iff_right₀ q.pos).mp (u.trans b)
  exact (h.gap e f j).trans (exp_le_exp.mpr ((div_le_div_iff₀ d p).mpr (by linarith)))

theorem uniform_gap (s : ThermalBound.Scalar l 1) :
    ∃ R > 0, ∃ δ > 0, ∀ q : Mesh 1, q.a < δ →
      ∀ x y : ℕ, R ≤ q.a*x → R ≤ q.a*y → ∀ j : ℕ,
        unitWeight (bareList l (beta 1 q.a) x y) (j+1) ≤ exp (-q.a/R) := by
  obtain ⟨P,f,e⟩ := bootstrap s
  obtain ⟨L,b⟩ := e.exists
  have v : Tendsto (fun q : Mesh 1 => q.a) (comap Mesh.a (𝓝 0)) (𝓝 0) := tendsto_comap
  have u : Tendsto (fun q : Mesh 1 => q.a*width (Discrete.initial id L q)) (comap Mesh.a (𝓝 0)) (𝓝 L) :=
    width_tracks (G:=id) v b.1
  have w := b.boot f v (width_tracks (G:=id) v b.1)
  have d := eventually_comap.mp (w.and (u.eventually (gt_mem_nhds
    (show L < 2*L by linarith [b.1]))))
  obtain ⟨δ,h,t⟩ := Metric.eventually_nhds_iff.mp d
  refine ⟨2*L,by linarith [b.1],δ,h,fun q a x y m n j => ?_⟩
  have z := t (by simpa only [Real.dist_eq,sub_zero,abs_of_pos q.pos] using a :
    dist q.a 0 < δ) q rfl
  exact z.1.physical (by linarith [b.1]) (le_of_lt z.2) m n j

#print axioms Ready.physical
#print axioms uniform_gap

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
