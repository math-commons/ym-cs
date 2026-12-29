import MarkedCylinder
import LateOrder

/-!
# Estimate an affine complex function on the interval from two separated readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}

lemma line_difference (b : ℂ) (u v : ℝ) (a : ℂ) :
    ‖(a+u*b)-(a+v*b)‖ = |u-v| * ‖b‖ := by
  rw [show (a+u*b)-(a+v*b) = ((u-v : ℝ) : ℂ) * b by push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]

lemma line_bound (a b : ℂ) (i : 3/4 ≤ u) (j : u ≤ 1) (k : v ≤ 1/2)
    (h : ‖a+u*b‖ ≤ C) (g : ‖a+v*b‖ ≤ C) (p : 0 ≤ T) (q : T ≤ 1) :
    ‖a+T*b‖ ≤ 9*C := by
  have r := norm_sub_le (a+u*b) (a+v*b)
  rw [line_difference] at r
  have s := mul_le_mul_of_nonneg_right
    (show 1/4 ≤ |u-v| from (by linarith : 1/4 ≤ u-v).trans (le_abs_self _)) (norm_nonneg b)
  have z : ‖b‖ ≤ 8*C := by linarith only [h,g,s,r]
  have t := norm_sub_norm_le (a+T*b) (a+u*b)
  rw [line_difference] at t
  have w := mul_le_mul_of_nonneg_right
    (show |T-u| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩) (norm_nonneg b)
  linarith only [t,w,h,z]

def ControlledLine (f : ℝ → ℝ) (W : ℕ → ℝ) (g : ℝ → ℂ) (p : ℂ) (L ε : ℝ) :=
  ∃ a b : ℂ, ∀ t : ℝ, L ≤ t →
    ‖(heatMass f W t : ℂ)*(g t-p) - (a + ((unitWeight W 1 ^ t : ℝ):ℂ)*b)‖ ≤ ε

#print axioms line_difference
#print axioms line_bound

end YMCS.Marked.InfiniteBox.Cylinder
