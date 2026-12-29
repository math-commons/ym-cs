import LoopTimeTower
/-!
# The very same cubes realize all separated six-clover correlations
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

abbrev volume (i : Index) := cube i.2 i.1

def ambient (n : ℕ) : Mesh 1 → Mesh 1 :=
  InfiniteBox.grid (show 0 < large n by unfold large; omega)

lemma ambient_size (n : ℕ) (w : Mesh 1) : (ambient n w).sides = cube w n := rfl

lemma cube_limit (n : ℕ) :
    Tendsto (ambient n) BoxControl.fine (approach thermalNode (sides (halfLength n))) := by
  have a : (large n:ℝ)/3 = halfLength n := by unfold large halfLength;push_cast;ring
  rw [← a,← cube_periods]
  exact Shell.Unpaired.rect_limit _ _ _ BoxControl.shrinks

def clover (l : ℕ) (D : Plan m) (X : Coordinates m) (i : Index) :=
  placed (ambient i.1) l D X i.2

lemma clover_read (l : ℕ) (D : Plan m) (X : Coordinates m) (i : Index) :
    clover l D X i = Torus.moment i.2.a (beta 1 i.2.a) l i.2.ref D.labels
      (lattice (volume i) X i.2) := rfl

lemma cube_clear {D : Plan m} (p : Function.Injective D.pos) :
    ∀ᶠ n in atTop, Clear D (sides (halfLength n)) := by
  have h : Tendsto halfLength atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ halfLength n by unfold halfLength;linarith)
      tendsto_natCast_atTop_atTop
  exact large_sides p h

lemma clover_limit (s : ThermalBound.Scalar l r) {D : Plan m} {X : Coordinates m}
    (p : Function.Injective D.pos) (t : InfiniteBox.Tracks D X) :
    Tendsto (clover l D X) tower (𝓝 (plane l D)) := by
  refine iter_limit ?_ (InfiniteBox.limit s p long_boxes)
  filter_upwards [cube_clear p] with n u
  exact placed_limit l u (cube_limit n) (fun _ => rfl) (fun _ => rfl) t

def Clovers (l : ℕ) (f : Filter Index) :=
  ∀ {m : ℕ} {D : Plan m} {X : Coordinates m}, Function.Injective D.pos →
    InfiniteBox.Tracks D X → Tendsto (clover l D X) f (𝓝 (plane l D))

theorem clovers (s : ThermalBound.Scalar l r) {f : Filter Index} (u : f ≤ tower) :
    Clovers l f := fun p t => (clover_limit s p t).mono_left u

end Bath

#print axioms Bath.ambient_size
#print axioms Bath.cube_limit
#print axioms Bath.clover_read
#print axioms Bath.cube_clear
#print axioms Bath.clover_limit
#print axioms Bath.clovers

end YMCS.Torus.WilsonLoop.Time
