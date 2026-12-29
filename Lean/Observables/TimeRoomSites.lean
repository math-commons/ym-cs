import TimeRoom

/-!
# Matching arbitrary tracked sites across all exterior lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Interior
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

def block (A B R : Beam) (E : Coordinates m) (w : Mesh 1) :=
  lattice (rect (A.len w) (B.len w) (R.len w) (R.len w)) E w

def readAt (l : ℕ) (A B : Beam) (P : Plan m) (E : Coordinates m) (w : Mesh 1) (j : ℕ) :=
  Torus.moment w.a (beta 1 w.a) l w.ref P.labels
    (lattice (dim j (A.len w) (B.len w)) E w)

lemma Room.window (h : Room A B R P) (e : Tracks P E) :
    ∀ᶠ w in BoxControl.fine, ∀ j,
      2 ≤ E w j 2 ∧ E w j 2 + 2 < (R.len w:ℤ) := by
  apply eventually_all.mpr
  intro j
  have v := e j 2
  have d := v.add (BoxControl.shrinks.mul_const 2)
  rw [zero_mul,add_zero] at d
  have t := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt v (h.2.1.2 j),d.eventually_lt R.reaches (h.2.2 j)] with w a b
  have i : 1 < E w j 2 := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add] at b
  exact ⟨by omega,by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b⟩

lemma Room.all_sites (h : Room A B R P) (e : Tracks P E) :
    ∀ᶠ w in BoxControl.fine,
      (∀ j, margin (R.len w) 2 (block A B R E w j)) ∧
      ∀ s j, LengthChange.Match (block A B R E w j)
        (lattice (rect (A.len w) (B.len w) (R.len w) s) E w j) := by
  filter_upwards [h.window e] with w d
  have y (s j) :
      ((lattice (rect (A.len w) (B.len w) (R.len w) s) E w j 2).val : ℤ) = E w j 2 := by
    have a := d j
    have b := LengthChange.count (A.len w) (B.len w) (R.len w) s
    have g := ZMod.val_intCast (n:=((rect (A.len w) (B.len w) (R.len w) s) 2).val) (E w j 2)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at g
    exact g
  constructor
  · intro j
    have v := y (R.len w) j
    have a := d j
    unfold block margin
    omega
  exact fun s j => ⟨rfl,rfl,Int.ofNat_inj.mp ((y _ j).trans (y s j).symm)⟩

#print axioms Room.window
#print axioms Room.all_sites

end YMCS.Marked.InfiniteBox.Cylinder.Interior
