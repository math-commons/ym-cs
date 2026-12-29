import CloverShellLarge
/-! Uniform exponential tails at the natural plaquette scale on every sufficiently large aligned cube. No coupling-dependent polynomial prefactor remains. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}
variable {C D : ℝ}

def CubeTails (k : ℤ) (β C : ℝ) (i : ℕ) :=
  ∀ d : Axis, ∀ s : ℝ,
    let e : Site (board 1 i) × Axis := (0,d)
    probability (Torus.gauge β) e s ≤ Real.exp (C-β*s/16) ∧
    probability (paired β k) e s ≤ Real.exp (C-β*s/16)

theorem cube_tails (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ i : ℕ, 0 < i →
      Real.log β ≤ (i:ℝ)^3 → CubeTails k β C i := by
  obtain ⟨C,u,t⟩ := cube_tilts k
  refine ⟨C/8+1,by positivity,?_⟩
  filter_upwards [t,eventually_ge_atTop 0] with β q p i h j d s
  have v := periodic_pure p h (flag_block d s)
  have b := periodic_pair p k h (flag_block d s)
  rw [flag_probability] at v b
  obtain ⟨a,e⟩ := q i h
  exact ⟨root_gain h j s (v.trans
    (board_large h (gauge_continuous β) (fun U => (gauge_pos β U).le) p a s d)),
    root_gain h j s (b.trans
      (board_large h (paired_cont β k) (paired_nonneg β k) p e s d))⟩

end YMCS.Marked.Shell
end
