import TimeSiteShift
import TimeRelative

/-!
# The physical one-site response at fixed period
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

lemma Admissible.one (a : Admissible A.size B.size T P) (l : ℕ)
    (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E) (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (fun w => (π₀ (Interior.readAt l A B P E w (D₁ w+1)) -
      π₀ (Interior.readAt l A B P E w (D₁ w)))/w.a) BoxControl.fine
      (𝓝 (deriv (curve π₀ l A.size B.size P) T)) := by
  obtain ⟨c,b,d⟩ := a
  have h := (((translated (A:=A) (B:=B) l c (b:=b) d e p 1).2 D₁ t).neg)
  simp only [iteratedDeriv_one,pow_one,neg_one_mul,neg_neg] at h
  refine h.congr fun w => ?_
  simp only [Stress.Time.step,Stress.Time.down,← neg_div,neg_sub]

lemma unit_limit (a : Admissible A.size B.size T P)
    (b : Admissible A.size B.size T (group P S (-T)))
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (fun w => (π₀ (Interior.readAt l A B P (nextSite E S) w (D₁ w+1)) -
      π₀ (Interior.readAt l A B P E w (D₁ w+1)))/w.a) BoxControl.fine
      (𝓝 (velocity π₀ l A.size B.size T P S)) := by
  refine ((b.one l p (past_tracks e S t) t).sub (a.one l p e t)).congr' ?_
  filter_upwards [Stress.many BoxControl.shrinks t (show 0 < T from a.1.1 2) 1] with w y
  have q := strip_at (T:=T) E P S D₁ l A B w y 0
  have r := strip_at (T:=T) E P S D₁ l A B w y 1
  have h : strip E S (fun _ => ((0:ℕ):ℤ)) = E := by funext w j i; simp [strip]
  rw [Nat.add_zero,h] at q
  simp only [Nat.cast_one] at r
  rw [q,r]
  unfold nextSite
  ring

#print axioms Admissible.one
#print axioms unit_limit

end YMCS.Marked.InfiniteBox.Cylinder.Motion
