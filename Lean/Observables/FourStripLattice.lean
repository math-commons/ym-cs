import FourStripRoom

/-!
# A single grid estimate for the two spatially separated families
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

def doubleRead (w : Mesh 1) (l a d t : ℕ) (x y : StateWord) :=
  entry w l (stack x.data y.data)
    (Fin.append (lattice (sheet w a a) (shifted x.data d) w)
      (lattice (sheet w a a) (shifted y.data t) w))

def baseLab (w : Mesh 1) (l a v : ℕ) (W : Fin m → StateWord) : Grid m :=
  fun i j => innerRP (beta 1 w.a) l (reading w l a v (W i)) (reading w l a v (W j))

def farLab (w : Mesh 1) (l a t d : ℕ) (W : Fin m → StateWord) : Grid m :=
  fun i j => innerRP (beta 1 w.a) l (displaced w l a t d (W i)) (displaced w l a t d (W j))

def swapLab (w : Mesh 1) (l a d t : ℕ) (W Z : Fin m → StateWord) (i j : Idx m) :=
  innerRP (beta 1 w.a) l (doubleRead w l a d t (Z i.2) (W i.1))
    (doubleRead w l a d t (W j.1) (Z j.2))

lemma both (e : cut w v = cut w c + 1 + s) (o : cut w t = cut w d + 1 + cut w c)
    (q : cut w a = cut w t + 1 + cut w v) (h : ready w a c a x) (g : ready w a c a y)
    (l : ℕ) (U : Field (sheet w a a)) :
    CrossTrace.duo e o q (localProbe w l a c x) (localProbe w l a c y) (start U) =
      doubleRead w l a d t x y U := by
  rw [doubleRead,shifted_lattice,shifted_lattice]
  exact duo_sites (Q:=y.data) e o q h.2 g.2 h.1 g.1 w l x.data U

def All (w : Mesh 1) (a c v t : ℕ) (W : Fin m → StateWord) :=
  ∀ i, ready w a c a (W i) ∧ ready w a c v (W i) ∧ ready w a c t (W i)

set_option maxHeartbeats 1400000 in
theorem at_cut (e : cut w v = cut w c + 1 + s) (o : cut w t = cut w d + 1 + cut w c)
    (q : cut w a = cut w t + 1 + cut w v) (h : All w a c v t W) (g : All w a c v t Z)
    (l : ℕ) (M : Grid m) :
    Test M (Padding.factor (beta 1 w.a) l (full w a) (full w a) (cut w v) (cut w t) (cut w a))
      (swapLab w l a d t W Z)
      (baseLab w l a v W) (farLab w l a t d W) (baseLab w l a v Z) (farLab w l a t d Z) := by
  have b := estimate (held w) l e o q M
    (fun i => probe_cont w l a c (W i)) (fun i => probe_cont w l a c (Z i))
  unfold joint at b
  simp_rw [fun i j i' j' => CrossTrace.identify (beta 1 w.a) l
      (both e o q (g i).1 (h j).1 l) (both e o q (h i').1 (g j').1 l),
    fun i j => CrossTrace.identify (beta 1 w.a) l (FourStrip.early (l:=l) (h i).2.1 e) (FourStrip.early (l:=l) (h j).2.1 e),
    fun i j => CrossTrace.identify (beta 1 w.a) l (FourStrip.late (l:=l) (h i).2.2 o) (FourStrip.late (l:=l) (h j).2.2 o),
    fun i j => CrossTrace.identify (beta 1 w.a) l (FourStrip.early (l:=l) (g i).2.1 e) (FourStrip.early (l:=l) (g j).2.1 e),
    fun i j => CrossTrace.identify (beta 1 w.a) l (FourStrip.late (l:=l) (g i).2.2 o) (FourStrip.late (l:=l) (g j).2.2 o)] at b
  exact b

#print axioms both
#print axioms at_cut

end YMCS.Marked.InfiniteBox.FourStrip
