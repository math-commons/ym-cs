import TimeLatticeShift

/-!
# Derivative and one-site lattice approximation at fixed time period
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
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

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

lemma count_prev (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) (a : 0 < T) :
    Stress.tracks Mesh.a BoxControl.fine (fun w => D₁ w - 1) T := by
  have v := (show Tendsto (fun w => w.a * (D₁ w:ℝ)) BoxControl.fine _ from t).sub
    BoxControl.shrinks
  rw [sub_zero] at v
  refine v.congr' ?_
  filter_upwards [Stress.many BoxControl.shrinks t a 1] with w y
  simp only [Nat.cast_sub y,Nat.cast_one,mul_sub,mul_one]

def increment (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m) (E : Coordinates m)
    (S : Fin m → Bool) (D₁ : Mesh 1 → ℕ) (w : Mesh 1) :=
  (π₀ (Interior.readAt l A B P (nextSite E S) w (D₁ w)) -
    π₀ (Interior.readAt l A B P E w (D₁ w)))/w.a

theorem site_limit (a : Admissible A.size B.size T P)
    (b : Admissible A.size B.size T (group P S (-T)))
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (increment π₀ l A B P E S D₁) BoxControl.fine
      (𝓝 (velocity π₀ l A.size B.size T P S)) := by
  have v : 0 < T := a.1.1 2
  refine (unit_limit a b l p e (count_prev t v)).congr' ?_
  filter_upwards [Stress.many BoxControl.shrinks t v 1] with w y
  rw [Nat.sub_add_cancel y]
  rfl

#print axioms count_prev
#print axioms site_limit

end YMCS.Marked.InfiniteBox.Cylinder.Motion
