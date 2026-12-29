import TimeVector

/-!
# Strict differentiability in every insertion time at distinct times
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

set_option maxHeartbeats 600000 in
lemma telescope (c : Clear P (cell T X Y)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (J : Finset (Fin m)) :
    (fun v : Times m × Times m => curve π₀ l X Y (vary P (region J v)) T -
      curve π₀ l X Y (vary P v.2) T -
      ∑ j ∈ J, speed π₀ l X Y T P (alone j) * (v.1-v.2) j) =o[𝓝 (0,0)]
        (fun v => v.1-v.2) := by
  induction J using Finset.induction_on with
  | empty =>
    apply isLittleO_iff.mpr
    intro ε h
    exact Eventually.of_forall fun v => by
      rw [show region ∅ v = v.2 by funext j; simp [region],sum_empty,sub_self,sub_zero,norm_zero]
      exact mul_nonneg h.le (norm_nonneg (v.1-v.2))
  | @insert i J h ih =>
    obtain ⟨b,r⟩ := (a i).packet.cuts c
    have y := r.estimate (ξ:=fun v => (vary P (region J v)).pos) l p (region_limit P J)
      (coord_limit i)
    have u := y.trans_isBigO (isBigO_of_le _ (fun v => norm_le_pi_norm (v.1-v.2) i))
    refine (ih.add u).congr (fun v => ?_) (fun _ => rfl)
    change _ + (curve π₀ l X Y (group (vary P (region J v)) (alone i) ((v.1-v.2) i)) T -
      curve π₀ l X Y (vary P (region J v)) T - speed π₀ l X Y T P (alone i) * (v.1-v.2) i) = _
    rw [region_insert P i h,sum_insert h]
    ring

theorem strict (c : Clear P (cell T X Y)) (a : ∀ j, Isolated P T j)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasStrictFDerivAt (fun v => curve π₀ l X Y (vary P v) T) (gradient π₀ l X Y T P) 0 := by
  apply hasStrictFDerivAt_iff_isLittleO.mpr
  refine (telescope c a l p univ).congr (fun v => ?_) (fun _ => rfl)
  rw [show region univ v = v.1 by funext j; simp [region],gradient_apply]

#print axioms telescope
#print axioms strict

end YMCS.Marked.InfiniteBox.Cylinder.Motion
