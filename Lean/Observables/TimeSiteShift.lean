import TimeGroup

/-!
# A relative site shift is the difference of two lattice period changes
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

def strip (E : Coordinates m) (S : Fin m → Bool) (v : Mesh 1 → ℤ) : Coordinates m :=
  fun w j i => E w j i + if S j && i == 2 then v w else 0

def past (E : Coordinates m) (S : Fin m → Bool) (M : Mesh 1 → ℕ) : Coordinates m :=
  strip E S (fun w => -(M w:ℤ))

def nextSite (E : Coordinates m) (S : Fin m → Bool) : Coordinates m :=
  strip E S (fun _ => 1)

lemma past_tracks (e : Tracks P E) (S : Fin m → Bool) (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tracks (group P S (-T)) (past E S D₁) := by
  intro j i
  unfold past strip
  simp only [group]
  split
  · refine ((e j i).add (Tendsto.neg t)).congr fun w => ?_
    simp [mul_add]
  simpa using e j i

lemma same_cast (j : ℤ) (r q n : ℕ) (b : n = r + q) :
    ((j + -(r:ℤ) : ℤ) : ZMod n) = ((j + (q:ℤ) : ℤ) : ZMod n) := by
  simp only [Int.cast_add,Int.cast_neg,Int.cast_natCast]
  apply congrArg ((j:ZMod n) + ·)
  apply neg_eq_of_add_eq_zero_right
  rw [← Nat.cast_add,← b,ZMod.natCast_self]

lemma strip_at (E : Coordinates m) (P : Plan m) (S : Fin m → Bool)
    (D₁ : Mesh 1 → ℕ) (l : ℕ) (A B : Beam) (w : Mesh 1) (a : 1 ≤ D₁ w)
    (q : ℕ) :
    Interior.readAt l A B (group P S (-T)) (past E S D₁) w (D₁ w+q) =
      Interior.readAt l A B P (strip E S (fun _ => (q:ℤ))) w (D₁ w+q) := by
  unfold Interior.readAt
  apply congrArg (Torus.moment w.a (beta 1 w.a) l w.ref P.labels)
  funext j i
  simp only [lattice, past, strip]
  split
  next h =>
    obtain ⟨_,r⟩ := Bool.and_eq_true _ _ |>.mp h
    have : i = 2 := by simpa using r
    subst i
    apply same_cast
    change max 1 (D₁ w+q) = D₁ w+q
    omega
  rfl

#print axioms past_tracks
#print axioms same_cast
#print axioms strip_at

end YMCS.Marked.InfiniteBox.Cylinder.Motion
