import SeamWindow
/-!
# Velocity bound on a bounded interval of energy tilts
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}

def velocity (β : ℝ) (k : ℤ) (Y : Probe N) (x : ℝ) :=
  (β / tilt N β x) • probe (tilt N β x) k Y (total N (tilt N β x) k)

theorem speed (Y : Probe N) (k : ℤ) (u : 0 < tilt N β x) :
    HasDerivAt (fun t : ℝ => expectation (tilt N β t) k Y) (velocity β k Y x) x := by
  have d : HasDerivAt (tilt N β) (-(1 * (β / V N))) x :=
    ((hasDerivAt_id' x).mul_const _).const_sub _
  have h := (derivative Y k u).scomp x d
  rw [changeRate,smul_smul] at h
  have v := Vpos N
  rw [show -(1 * (β / V N)) * (-1 / (tilt N β x / V N)) = β / tilt N β x by field_simp] at h
  exact h

lemma tilt_bounds (u : 0 < β) (v : 2*C ≤ V N) (s : |x| ≤ C) :
    0 < tilt N β x ∧ |β / tilt N β x| ≤ 2 := by
  have h : β / 2 ≤ tilt N β x := by
    rw [tilt_eq]
    have a : x / V N ≤ 1/2 := (div_le_iff₀ (Vpos N)).mpr (by linarith [(abs_le.mp s).2])
    nlinarith
  have g := lt_of_lt_of_le (half_pos u) h
  rw [abs_of_pos (div_pos u g),div_le_iff₀ g]
  exact ⟨g,by linarith⟩

theorem speeds (q : Family lmt W b L) (k : ℤ) (i : Axis) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x : ℝ, |x| ≤ C → 0 < tilt (W j) (b j) x ∧
      ∀ F : Layer (W j) i, ‖velocity (b j) k (spatial F) x‖ ≤ δ := by
  filter_upwards [q.good,q.large.eventually (eventually_ge_atTop (2*C)),
    across q k i p (half_pos a)] with j t v w x s
  have r := tilt_bounds t.2.pos v s
  refine ⟨r.1,fun F => ?_⟩
  rw [velocity,_root_.norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul r.2 (w x s F).le (norm_nonneg _) two_pos.le).trans_eq (by ring)

#print axioms speed
#print axioms tilt_bounds
#print axioms speeds

end Seam

end YMCS.Marked.FiniteLevel.Flow
