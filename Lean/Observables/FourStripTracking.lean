import FourStripMesh

/-!
# Tracking the adjacent pair with two different displacements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

def cat (X : Coordinates m) (Y : Coordinates n) : Coordinates (m+n) :=
  fun w => Fin.append (X w) (Y w)

lemma cat_tracks (p : Tracks P X) (q : Tracks D Y) : Tracks (stack P D) (cat X Y) := by
  intro j i
  induction j using Fin.addCases with
  | left k => simpa [stack,cat] using p k i
  | right k => simpa [stack,cat] using q k i

lemma cat_sites (N : Shape) (w : Mesh 1) (X : Coordinates m) (Y : Coordinates n) :
    lattice N (cat X Y) w = Fin.append (lattice N X w) (lattice N Y w) := by
  funext j
  induction j using Fin.addCases with
  | left k => funext i; simp [lattice,cat]
  | right k => funext i; simp [lattice,cat]

def pairValue (l : ℕ) (L : Period) (P : Plan m) (D : Plan n) :=
  sign D * physical l (pair P D) L

lemma read_limit (l : ℕ) (h : Clear (pair P D) L)
    (b : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (e : ∀ w, (G w).ref = w.ref)
    (x : Tracks P X) (y : Tracks D Y) :
    Tendsto (fun w => innerRP (beta 1 w.a) l
      (entry w l P (lattice (G w).sides X w)) (entry w l D (lattice (G w).sides Y w)))
      BoxControl.fine (𝓝 (pairValue l L P D)) := by
  refine ((placed_limit l h b q e (tracks_pair x y)).const_mul (sign D)).congr fun w => ?_
  unfold placed Torus.moment innerRP
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  rw [entry_star,mul_left_comm (entry ..) (sign D),Fin.prod_univ_add]
  refine congrArg (sign D * ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun k _ => by simp [pair,doubled];rfl
  refine prod_congr rfl fun k _ => ?_
  have a := mirror_lattice (G w).sides X Y w k
  simp only [pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref (D.labels k) x U) a

def placedTwo (d t : ℕ) (x y : StateWord) :=
  stack (move x.data ((d:ℝ)/3)) (move y.data ((t:ℝ)/3))

lemma double_eq (w : Mesh 1) (l a d t : ℕ) (x y : StateWord) :
    doubleRead w l a d t x y =
      entry w l (placedTwo d t x y) (lattice (sheet w a a)
        (cat (shifted x.data d) (shifted y.data t)) w) := by
  rw [cat_sites]
  rfl

#print axioms cat_tracks
#print axioms cat_sites
#print axioms read_limit
#print axioms double_eq

end YMCS.Marked.InfiniteBox.FourStrip
