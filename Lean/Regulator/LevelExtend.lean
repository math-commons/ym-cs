import LevelCross
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

def DoubleTest (f h : Period → ℝ) (U V W : Set ℝ) :=
  ∀ t ∈ U, ∀ x ∈ V, ∀ y ∈ W,
    SameDefect f h (cell t x y) (cell (2*t) x y)

lemma DoubleTest.extend (e : DoubleTest f h U V W) (a : Traces f) (b : Traces h)
    (u : Determines U) (v : Determines V) (w : Determines W)
    (r : 0 < t) (p : 0 < x) (q : 0 < y) :
    SameDefect f h (cell t x y) (cell (2*t) x y) := by
  have d : 0 < 2*t := by positivity
  have i (z) (m : z ∈ V) (l) (n : l ∈ W) :
      SameDefect f h (cell t z l) (cell (2*t) z l) := by
    have c := a.curve (v.1 _ m) (w.1 _ n)
    have k := b.curve (v.1 _ m) (w.1 _ n)
    exact u.cross (A := fun t => cell t z l) (B := fun t => cell (2*t) z l)
      c k c.twice k.twice (fun _ g => e _ g _ m _ n) r
  have j (z) (m : z ∈ V) :
      SameDefect f h (cell y t z) (cell y (2*t) z) := by
    have s := v.1 z m
    exact w.cross (A := fun y => cell y t z) (B := fun y => cell y (2*t) z)
      (a.curve r s) (b.curve r s) (a.curve d s) (b.curve d s)
      (fun l n => (i z m l n).turn a b r s (w.1 _ n) d s (w.1 _ n)) q
  have k := v.cross (A := fun x => cell x y t) (B := fun x => cell x y (2*t))
    (a.curve q r) (b.curve q r) (a.curve q d) (b.curve q d)
    (fun z m => (j z m).turn a b q r (v.1 _ m) q d (v.1 _ m)) p
  exact k.turn a b p q r p q d

end
end YMCS.Torus.ObservationGrid
