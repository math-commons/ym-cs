import SignedFivePolyDrive
/-! Exact finite-volume changes between any two positive inverse couplings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

theorem poly_integral (k : ℤ) (x : Fin n → Site N) (p : Fin n → Label)
    (u₀ : 0 < b) (v₀ : 0 < c) :
    (∫ t in b..c, polyDrive k x p univ (fun _ => 1) t) =
      polyWord k x p univ (fun _ => 1) c - polyWord k x p univ (fun _ => 1) b := by
  have y (t) (e : t ∈ Set.uIcc b c) : 0 < t := lt_of_lt_of_le (lt_min u₀ v₀) e.1
  have a : ContinuousOn (polyDrive k x p univ (fun _ => 1)) (Set.uIcc b c) :=
    fun t e => (drive_continuous k (y t e) continuous_const).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t e => drive_derivative k (y t e) continuous_const (fun _ => norm_one.le)) a.intervalIntegrable

def diffMean (k : ℤ) (q : Mesh 1) (b : ℝ) :=
  baseMean b k (0 : Site q.sides) (diag 0) - baseMean b k (0 : Site (cube q.ref)) (diag 0)

def diffDrive (k : ℤ) (q : Mesh 1) (b : ℝ) :=
  meanDrive k (0 : Site q.sides) (diag 0) b - meanDrive k (0 : Site (cube q.ref)) (diag 0) b

theorem diag_integral (k : ℤ) (q : Mesh 1) (u₀ : 0 < b) (v₀ : 0 < c) :
    (∫ t in b..c, diffDrive k q t) = diffMean k q c - diffMean k q b := by
  have y (t) (e : t ∈ Set.uIcc b c) : 0 < t := lt_of_lt_of_le (lt_min u₀ v₀) e.1
  have a : ContinuousOn (diffDrive k q) (Set.uIcc b c) := fun t e =>
    ((meanDrive_cont k _ _ (y t e)).sub (meanDrive_cont k _ _ (y t e))).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t e => (meanDrive_deriv k _ _ (y t e)).sub (meanDrive_deriv k _ _ (y t e))) a.intervalIntegrable

end YMCS.Marked.Shell.LocalPhase
end
