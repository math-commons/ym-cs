import CloverShellTangent
/-! Both actual positive laws satisfy the global relative energy moment uniformly over sufficiently wide rectangular shapes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

lemma paired_cont (β : ℝ) (k : ℤ) : Continuous (paired (N:=N) β k) :=
  (gauge_continuous β).mul ((determinant_continuous k).norm.pow 2)

def controlled (β z : ℝ) (w : Field N → ℝ) :=
  β * avg w energy ≤ z * Forest.count N + 9 * Real.log β

theorem bare_moments (k : ℤ) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ᶠ β : ℝ in atTop, ∀ N : Shape, Forest.Wide N →
      controlled β z (Torus.gauge (N:=N) β) ∧ controlled β z (paired (N:=N) β k) := by
  obtain ⟨D,a⟩ := prices (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨C,u,q⟩ := WilsonBall.initial_ball k
  refine ⟨2 * Forest.slope C 0 D,by
    have := a.price
    unfold Forest.slope
    positivity,?_⟩
  filter_upwards [q,eventually_ge_atTop (1:ℝ)] with β g h N v
  have r := g v (C:=C) (t:=1/2) (c:=1/2) le_rfl (by norm_num)
  obtain ⟨l,m⟩ := both_positive (zero_le_one.trans h) k N
  have L : SingleMoment (Torus.gauge β) (mass N (Torus.gauge β)) (1/2) β
      (treePrice N β C 0 D) :=
    r.empty.relative v a h (fun U => (gauge_pos β U).le) (gauge_integrable β)
      (fun j U => by
        change Torus.gauge β (rotate j U) = Torus.gauge β U
        simp only [Torus.gauge,energy_rotated]) le_rfl l
  have M : SingleMoment (paired β k) (mass N (paired β k)) (1/2) β
      (treePrice N β C 0 D) :=
    r.pair.relative v a h (paired_nonneg β k) (paired_integrable β k)
      (fun j U => by
        change paired β k (rotate j U) = paired β k U
        simp only [paired,Torus.gauge,energy_rotated,determinant_rotated]) le_rfl m
  have a₁ := energy_moment (gauge_continuous β) (fun U => (gauge_pos β U).le) l L
  have a₂ := energy_moment (paired_cont β k) (paired_nonneg β k) m M
  unfold treePrice at a₁ a₂
  constructor <;> unfold controlled <;> linarith

end YMCS.Marked.Shell
end
