import TimeJoint

/-!
# The common translation direction and the lattice sum rule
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

variable {b₀ : Fin m → ℤ} {o : Fin m}

open Asymptotics

lemma direction (c : Clear P (cell T X Y)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (v : Times m) :
    HasDerivAt (fun t : ℝ => curve π₀ l X Y (vary P (t • v)) T)
      (∑ j, speed π₀ l X Y T P (alone j) * v j) 0 := by
  have w := (strict c a l p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).smul_const v) (zero_smul ℝ v).symm
  rw [one_smul,gradient_apply] at w
  exact w

theorem balance (c : Clear P (cell T X Y)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    (∑ j, speed π₀ l X Y T P (alone j)) = 0 := by
  have h := direction c a l p (fun _ => 1)
  simp only [mul_one] at h
  apply h.unique
  refine (hasDerivAt_const (0:ℝ) (curve π₀ l X Y P T)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun t => ?_
  have r : vary P (t • (fun _ => 1 : Times m)) = shift P (fun i => if i = 2 then t else 0) := by
    simp [vary,shift]
  simp only [r]
  exact congrArg π₀ (translation l c _).symm

theorem balance_limit (c : Clear P (cell T A.size B.size)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (fun w => ∑ j, increment π₀ l A B P E (alone j) D₁ w)
      BoxControl.fine (𝓝 0) := by
  rw [← balance c a l p]
  exact tendsto_finsetSum univ fun j _ => (insertion (a j) c l p e t).2

#print axioms direction
#print axioms balance
#print axioms balance_limit

end YMCS.Marked.InfiniteBox.Cylinder.Motion
