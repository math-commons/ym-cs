import TimeWinding

/-!
# A common limit for all lattice representatives of a group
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

def reroute (E : Coordinates m) (b₀ : Fin m → ℤ) (D₁ : Mesh 1 → ℕ) : Coordinates m :=
  fun w j i => E w j i + if i = 2 then b₀ j * (D₁ w:ℤ) else 0

lemma reroute_tracks (e : Tracks P E) (b₀ : Fin m → ℤ)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tracks (wind P b₀ T) (reroute E b₀ D₁) := by
  intro j i
  by_cases h : i = 2
  · subst i
    simp only [wind,reroute,if_true]
    refine ((e j 2).add (Tendsto.const_mul (b₀ j:ℝ) t)).congr fun w => ?_
    push_cast
    ring
  simpa [wind,reroute,h] using e j i

lemma routed_value (P : Plan m) (E : Coordinates m) (b₀ : Fin m → ℤ)
    (l : ℕ) (A B : Beam) (T : ℝ) (w : Mesh 1) (D₁ : Mesh 1 → ℕ) (a : 1 ≤ D₁ w) :
    Interior.readAt l A B (wind P b₀ T) (reroute E b₀ D₁) w (D₁ w) =
      Interior.readAt l A B P E w (D₁ w) := by
  unfold Interior.readAt
  apply congrArg (Torus.moment w.a (beta 1 w.a) l w.ref P.labels)
  funext j i
  by_cases h : i = 2
  · subst i
    have y : ((D₁ w:ℕ) : ZMod (dim (D₁ w) (A.len w) (B.len w) 2).val) = 0 := by
      have r : (dim (D₁ w) (A.len w) (B.len w) 2).val = D₁ w := max_eq_right a
      rw [r,ZMod.natCast_self]
    simp only [lattice,reroute,if_true,Int.cast_add,Int.cast_mul,Int.cast_natCast,y,
      mul_zero,add_zero]
  simp [lattice,reroute,h]

lemma routed_step (P : Plan m) (E : Coordinates m) (b₀ : Fin m → ℤ) (S : Fin m → Bool)
    (l : ℕ) (π₀ : ℂ →L[ℝ] ℝ) (A B : Beam) (T : ℝ) (w : Mesh 1)
    (D₁ : Mesh 1 → ℕ) (a : 1 ≤ D₁ w) :
    increment π₀ l A B (wind P b₀ T) (reroute E b₀ D₁) S D₁ w =
      increment π₀ l A B P E S D₁ w := by
  have h : nextSite (reroute E b₀ D₁) S = reroute (nextSite E S) b₀ D₁ := by
    funext i j k
    simp only [nextSite,reroute,strip]
    ring
  unfold increment
  rw [h,routed_value _ _ _ _ _ _ _ _ _ a,routed_value _ _ _ _ _ _ _ _ _ a]

#print axioms reroute_tracks
#print axioms routed_value
#print axioms routed_step

end YMCS.Marked.InfiniteBox.Cylinder.Motion
