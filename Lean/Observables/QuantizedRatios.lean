import QuantizeProb

/-!
# Normalizing the three volumes by two bulk-free ratios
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
open Quantize (Pairs Table Fits rate)
variable {o : Fin m}

def traceAt (w : Mesh 1) (l a t : ℕ) :=
  mass (beta 1 w.a) l (full w a) (full w a) (cut w t) (cut w t)

lemma trace_pos (w : Mesh 1) (l a t : ℕ) : 0 < traceAt w l a t :=
  mass_pos (held w) _ _ _ _

def scale (w : Mesh 1) (l a t : ℕ) (H : ℝ) := Real.sqrt (H / traceAt w l a t)

lemma prices (w : Mesh 1) (l : ℕ) (p : 0 ≤ H) (f : v = t+t) (g : a = t+v) :
    scale w l a t H ^ 4 * traceAt w l a v = H^2/toll l a a t v w ∧
    scale w l a t H ^ 2 * traceAt w l a t = H ∧
    scale w l a t H ^ 6 * traceAt w l a a = H^3/toll l a a t v w/toll l a a v a w := by
  have b := trace_pos w l a t
  have c := trace_pos w l a v
  have d := trace_pos w l a a
  have i : scale w l a t H ^ 2 = H / traceAt w l a t := Real.sq_sqrt (by positivity)
  have j : toll l a a t v w = traceAt w l a t*traceAt w l a t/traceAt w l a v := by
    rw [toll,show v-t=t by omega];rfl
  have k : toll l a a v a w = traceAt w l a v*traceAt w l a t/traceAt w l a a := by
    rw [toll,show a-v=t by omega];rfl
  rw [j,k,show 4 = 2*2 from rfl,show 6 = 2*3 from rfl,pow_mul,pow_mul,i]
  exact ⟨by field_simp,by field_simp,by field_simp⟩

lemma blank_probe (w : Mesh 1) (l a c : ℕ) :
    localProbe w l a c empty = fun _ => 1 := by
  funext U
  simp [localProbe,inset,entry,empty]

#print axioms trace_pos
#print axioms prices
#print axioms blank_probe

end YMCS.Marked.InfiniteBox.Quantized
