import TimeSlots
/-!
# Independent retained links and auxiliary links before fixing the frame
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

def select (U V : Torus.Field M) : Torus.Field M :=
  fun e => if e.2 = 2 then V e else U e

def exchange (p : Pair M) : Pair M := (select p.1 p.2, select p.2 p.1)

theorem exchange_law (M : Shape) :
    MeasurePreserving exchange ((prior M).prod (prior M)) ((prior M).prod (prior M)) := by
  letI : (prior M).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : ((prior M).prod (prior M)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have c : Continuous (exchange (M:=M)) := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro e <;>
      simp only [select] <;> split <;> fun_prop
  apply Bridge.preserve c
  · apply Prod.ext <;> funext e <;> simp [exchange,select]
  · intro p q
    apply Prod.ext <;> funext e <;>
      simp only [exchange,select,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply] <;> split <;> rfl
  intro p
  refine ⟨exchange p,?_⟩
  apply Prod.ext <;> funext e <;> by_cases t : e.2 = 2 <;> simp [exchange,select,t]

def right (U : Torus.Field M) : Torus.Field M := fun e =>
  if e.2 = 2 then 1 else U e * U (Torus.step e.1 e.2,2)

def shifted (U V : Torus.Field M) : Torus.Field M :=
  fun e => (U (e.1,2))⁻¹ * V e * right U e

lemma shift_cont (M : Shape) : Continuous (Function.uncurry (shifted (M:=M))) := by
  apply continuous_pi
  intro e
  simp only [Function.uncurry,shifted,right]
  split <;> fun_prop

lemma shift_law (U : Torus.Field M) :
    MeasurePreserving (shifted U) (prior M) (prior M) := by
  let A : Torus.Field M := fun e => (U (e.1,2))⁻¹
  exact Vacuum.Slice.fixed_frame A (right U)

def unpack (p : Pair M) : Torus.Field (twice M) :=
  join ((exchange p).1,shifted (exchange p).1 (exchange p).2)

lemma unpack_cont (M : Shape) : Continuous (unpack (M:=M)) := by
  have c : Continuous (exchange (M:=M)) := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro e <;>
      simp only [select] <;> split <;> fun_prop
  exact (join_cont M).comp (c.fst.prodMk ((shift_cont M).comp c))

theorem unpack_law (M : Shape) :
    MeasurePreserving unpack ((prior M).prod (prior M)) (prior (twice M)) := by
  have a := (MeasurePreserving.id (prior M)).skew_product (shift_cont M).measurable
    (ae_of_all _ fun U => (shift_law U).map_eq)
  exact (join_law M).comp (a.comp (exchange_law M))

end Decimation

#print axioms Decimation.exchange_law
#print axioms Decimation.shift_cont
#print axioms Decimation.shift_law
#print axioms Decimation.unpack_cont
#print axioms Decimation.unpack_law

end FiveBox
end YMCS.Marked.FiniteLevel
