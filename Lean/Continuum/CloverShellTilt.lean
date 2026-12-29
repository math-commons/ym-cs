import CloverShellCharge
/-! The price for exponentially tilting the total Wilson energy on a repeated cube, for both physical comparison laws. -/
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

lemma board_count (h : 0 < i) : Forest.count (board 1 i) = 64 * (i:ℝ)^3 := by
  have f (N : Shape) : Fintype.card (Site N) = ∏ j, (N j).val := by simp [Site]
  simp [Forest.count,f,board_dim h,Axis]
  ring

lemma board_wide (h : 0 < i) : Forest.Wide (board 1 i) := by
  intro d
  rw [board_dim h]
  omega

def logRate (C β : ℝ) (i : ℕ) := C * (i:ℝ)^3 + 9/2 * Real.log β

def tiltedCube (β C : ℝ) (i : ℕ) (w : Field (board 1 i) → ℝ) :=
  SingleMoment w (mass (board 1 i) w) (1/2) β (logRate C β i)

theorem cube_tilts (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ β : ℝ in atTop, ∀ i : ℕ, 0 < i →
      tiltedCube β C i (Torus.gauge β) ∧ tiltedCube β C i (paired β k) := by
  obtain ⟨D,a⟩ := prices (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨C,u,q⟩ := WilsonBall.initial_ball k
  refine ⟨64 * Forest.slope C 0 D,by
    have := a.price
    unfold Forest.slope
    positivity,?_⟩
  filter_upwards [q,eventually_ge_atTop (1:ℝ)] with β g h i b
  have v := board_wide b
  have r := g v (C:=C) (t:=1/2) (c:=1/2) le_rfl (by norm_num)
  obtain ⟨l,m⟩ := both_positive (zero_le_one.trans h) k (board 1 i)
  have t : logRate (64 * Forest.slope C 0 D) β i = treePrice (board 1 i) β C 0 D := by
    rw [logRate,treePrice,board_count b]; ring
  unfold tiltedCube
  rw [t]
  exact ⟨r.empty.relative v a h (fun U => (gauge_pos β U).le) (gauge_integrable β)
    (fun j U => by
      change Torus.gauge β (rotate j U) = Torus.gauge β U
      simp only [Torus.gauge,energy_rotated]) le_rfl l,
    r.pair.relative v a h (paired_nonneg β k) (paired_integrable β k)
    (fun j U => by
      change paired β k (rotate j U) = paired β k U
      simp only [paired,Torus.gauge,energy_rotated,determinant_rotated]) le_rfl m⟩

end YMCS.Marked.Shell
end
