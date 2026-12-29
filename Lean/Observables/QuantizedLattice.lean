import QuantizedRatios

/-!
# Uncrossed four-strip products on the lattice
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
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

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

def jointLab (w : Mesh 1) (l a d t : ℕ) (W Z : Fin m → StateWord) : Table m :=
  fun i j => innerRP (beta 1 w.a) l (doubleRead w l a d t (Z i.2) (W i.1))
    (doubleRead w l a d t (Z j.2) (W j.1))

set_option maxHeartbeats 1400000 in
theorem at_cut (e : cut w v = cut w c + 1 + s) (k : cut w t = cut w d + 1 + cut w c)
    (q : cut w a = cut w t + 1 + cut w v) (b : cut w v = cut w t + 1 + cut w t)
    (h : All w a c v t W) (g : All w a c v t Z) (x : W o = empty) (y : Z o = empty)
    (l : ℕ) (p : 0 ≤ H) (f : v = t+t) (j : a = t+v) :
    Quantize.Fits o (Quantize.rate (H^2/toll l a a t v w) (baseLab w l a v W))
      (Quantize.rate H (farLab w l a t d Z))
      (Quantize.rate (H^3/toll l a a t v w/toll l a a v a w) (jointLab w l a d t W Z)) := by
  have u := Quantize.probability (held w) l (scale w l a t H) e k q b
    (fun i => probe_cont w l a c (W i)) (fun i => probe_cont w l a c (Z i))
    (o:=o) (by rw [x,blank_probe]) (by rw [y,blank_probe])
  simp_rw [fun i j i' j' => CrossTrace.identify (beta 1 w.a) l
      (both e k q (g i).1 (h j).1 l) (both e k q (g i').1 (h j').1 l),
    fun i j => CrossTrace.identify (beta 1 w.a) l (FourStrip.early (l:=l) (h i).2.1 e) (FourStrip.early (l:=l) (h j).2.1 e),
    fun i j => CrossTrace.identify (beta 1 w.a) l (FourStrip.late (l:=l) (g i).2.2 k) (FourStrip.late (l:=l) (g j).2.2 k)] at u
  obtain ⟨r₁,r₂,r₃⟩ := prices w l p f j
  rw [← r₁,← r₃]
  unfold traceAt at r₂
  rw [r₂] at u
  exact u

#print axioms at_cut

end YMCS.Marked.InfiniteBox.Quantized
