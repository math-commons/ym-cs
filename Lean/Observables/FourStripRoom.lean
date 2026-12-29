import FourStripJoin

/-!
# Using fixed local words on three related grids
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

def Short (c : ℕ) (x : StateWord) := ∀ j, x.data.pos j 2 < (c:ℝ)/3

def points (w : Mesh 1) (a c : ℕ) (x : StateWord) :=
  lattice (sheet w a c) (round x.data) w

def ready (w : Mesh 1) (a c v : ℕ) (x : StateWord) :=
  (∀ j, margin (cut w c) 2 (points w a c x j)) ∧
    ∀ j, Together (points w a c x j) (points w a v x j)

lemma short_ready (g : 0 < c) (h : c ≤ v) (k : v ≤ a) (f : Short c x) :
    ∀ᶠ w in BoxControl.fine, ready w a c v x := by
  have m (j) := (sheet_margin (P:=x.data) g (h.trans k) j (x.upper.2 j) (f j)).and
    (sheet_margin (P:=x.data) (g.trans_le h) k j (x.upper.2 j)
      ((f j).trans_le (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))))
  filter_upwards [eventually_all.mpr m] with w d
  refine ⟨fun j => (d j).1.1,fun j => ⟨rfl,rfl,?_⟩⟩
  exact (d j).1.2.2.2.trans (d j).2.2.2.2.symm

def localProbe (w : Mesh 1) (l a c : ℕ) (x : StateWord) :
    Probe (full w a) (full w a) (cut w c) :=
  inset w l x.data (points w a c x)

lemma probe_cont (w : Mesh 1) (l a c : ℕ) (x : StateWord) :
    Continuous (localProbe w l a c x) :=
  (entry_cont w l x.data (points w a c x)).comp fill_cont

def reading (w : Mesh 1) (l a c : ℕ) (x : StateWord) :=
  entry w l x.data (points w a c x)

def displaced (w : Mesh 1) (l a c d : ℕ) (x : StateWord) :=
  entry w l x.data (lattice (sheet w a c) (shifted x.data d) w)

lemma early (h : ready w a c v x) (e : cut w v = cut w c + 1 + s)
    (U : Field (sheet w a v)) :
    earlyPart e (localProbe w l a c x) (start U) = reading w l a v x U :=
  at_front e h.2 h.1 w l x.data U

lemma late (h : ready w a c t x) (o : cut w t = cut w d + 1 + cut w c)
    (U : Field (sheet w a t)) :
    latePart o (localProbe w l a c x) (start U) = displaced w l a t d x U := by
  rw [displaced,shifted_lattice]
  exact at_back o h.2 h.1 w l x.data U

#print axioms short_ready
#print axioms probe_cont
#print axioms early
#print axioms late

end YMCS.Marked.InfiniteBox.FourStrip
