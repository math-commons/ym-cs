import LoopTimeRectSite
/-!
# Integer shifts and reflection on a rectangular period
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle
abbrev Obs (i : Box) := Field i.shape → ℂ
variable {i : Box} {f g : Obs i} {d k m h q : ℤ}

def length (i : Box) : ℤ := half i + (1:ℤ)

lemma size (i : Box) : ((i.shape 2).val:ℤ) = length i + length i := by
  rw [show (i.shape 2).val = half i+1+half i+1 from split i]
  unfold length
  omega

def tr (d : ℤ) (f : Obs i) : Obs i := fun U => f (shiftBy d U)
def flip (f : Obs i) : Obs i := fun U => conj (f ((origin (period i)).mirror U))
def twin (f : Obs i) := flip f * f

open Corridor (shift_sum)

lemma tr_zero (f : Obs i) : tr 0 f = f := by
  have h : Plane.join (N:=i.shape) 0 0 = 0 := by funext j; fin_cases j <;> rfl
  funext U
  refine congrArg f (funext fun e => ?_)
  simp only [shiftBy,Int.cast_zero,h,Rigid.slide,Rigid.addr]
  change U (e.1 + 0,e.2) = _
  rw [add_zero]

lemma tr_tr (d k : ℤ) (f : Obs i) : tr d (tr k f) = tr (d+k) f := by
  funext U
  simp only [tr,shift_sum,Int.cast_add]

lemma tr_period (d : ℤ) (f : Obs i) :
    tr (d+(length i+length i)) f = tr d f := by
  funext U
  simp only [tr,← size,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero]

lemma tr_mul (d : ℤ) (f g : Obs i) : tr d (f*g) = tr d f * tr d g := rfl

lemma tr_cont (d : ℤ) (h : Continuous f) : Continuous (tr d f) := translate_cont _ h

lemma flip_cont (h : Continuous f) : Continuous (flip f) :=
  Complex.continuous_conj.comp (h.comp (origin _).mirror_cont)

lemma flip_mul (f g : Obs i) : flip (f*g) = flip f * flip g := by funext U; exact map_mul _ _ _

lemma flip_flip (f : Obs i) : flip (flip f) = f := by
  funext U
  simp only [flip,Cut.mirror_twice,starRingEnd_self_apply]

lemma flip_tr (d : ℤ) (f : Obs i) : flip (tr d f) = tr (-d) (flip f) := by
  funext U
  simp only [flip,tr,mirror_link,Int.cast_neg,shift_sum]
  have h : LinkRP.reflectField (shiftBy (-(d:Stamp (i.shape))) U) =
      shiftBy d (LinkRP.reflectField U) := by
    have k := congrArg (shiftBy (d:Stamp (i.shape))) (reflect_shift (-(d:Stamp (i.shape))) U)
    rw [shift_sum,neg_add_cancel] at k
    have z (V : Field i.shape) : shiftBy 0 V = V := by
      have p : Plane.join (N:=i.shape) 0 0 = 0 := by funext j; fin_cases j <;> rfl
      funext e
      simp only [shiftBy,p,Rigid.slide,Rigid.addr]
      change V (e.1 + 0,e.2) = _
      rw [add_zero]
    rwa [z] at k
  rw [h,shift_sum,add_comm]

lemma flip_twin (f : Obs i) : flip (twin f) = twin f := by
  rw [twin,flip_mul,flip_flip,mul_comm]

lemma twin_cont (h : Continuous f) : Continuous (twin f) := (flip_cont h).mul h

lemma twin_mul (f g : Obs i) : twin (f*g) = twin f * twin g := by
  rw [twin,twin,twin,flip_mul]
  ring


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.size
#print axioms Mixed.Rectangle.tr_zero
#print axioms Mixed.Rectangle.tr_tr
#print axioms Mixed.Rectangle.tr_period
#print axioms Mixed.Rectangle.tr_mul
#print axioms Mixed.Rectangle.tr_cont
#print axioms Mixed.Rectangle.flip_cont
#print axioms Mixed.Rectangle.flip_mul
#print axioms Mixed.Rectangle.flip_flip
#print axioms Mixed.Rectangle.flip_tr
#print axioms Mixed.Rectangle.flip_twin
#print axioms Mixed.Rectangle.twin_cont
#print axioms Mixed.Rectangle.twin_mul

end YMCS.Torus.WilsonLoop.Time
