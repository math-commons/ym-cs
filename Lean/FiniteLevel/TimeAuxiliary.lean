import TimeFrame
/-!
# Two independent high links per retained site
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

abbrev High (M : Shape) := Site M × Fin 2 → SU
def law (M : Shape) := Vacuum.Slice.law (Site M × Fin 2)
instance high_prob (M : Shape) : IsProbabilityMeasure (law M) := Vacuum.Slice.prob_law _

def pad (V : High M) : Torus.Field M :=
  fun e => Fin.lastCases 1 (fun i => V (e.1,i)) e.2
def forget (V : Torus.Field M) : High M :=
  fun e => V (e.1,e.2.castSucc)

lemma pad_time (V : High M) (x : Site M) : pad V (x,2) = 1 := rfl
lemma pad_space (V : High M) (x : Site M) (i : Fin 2) :
    pad V (x,i.castSucc) = V (x,i) := by simp [pad]

lemma forget_pad (V : High M) : forget (pad V) = V := by
  funext e
  simp [forget,pad_space]

theorem forget_law (M : Shape) : MeasurePreserving forget (prior M) (law M) := by
  unfold prior law Vacuum.Slice.law
  refine Bridge.preserve (continuous_pi fun _ => continuous_apply _) rfl (fun _ _ => rfl) ?_
  exact fun V => ⟨_,forget_pad V⟩

def expand (Q : Torus.Field M) (V : High M) := planted Q (pad V)

lemma expand_forget (Q V : Torus.Field M) : expand Q (forget V) = planted Q V := by
  have z : select (pad (forget V)*Q) Q = select (V*Q) Q := by
    funext e
    rcases e with ⟨x,i⟩
    cases i using Fin.lastCases
    · rfl
    rename_i i
    simp [select,pad_space,forget,
      show i.castSucc ≠ (2:Axis) from Fin.castSucc_ne_last _]
  rw [expand,planted,z,planted]

lemma expanded_cont (Q : Torus.Field M) : Continuous (expand Q) := by
  have c : Continuous (fun V : High M => (select Q 1,select (pad V*Q) Q)) := by
    apply continuous_const.prodMk
    apply continuous_pi
    rintro ⟨x,i⟩
    cases i using Fin.lastCases
    · exact continuous_const
    rename_i i
    simp only [select,Pi.mul_apply,pad_space,show i.castSucc ≠ (2:Axis) from Fin.castSucc_ne_last _,if_false]
    fun_prop
  exact (join_cont M).comp c

end Decimation

#print axioms Decimation.pad_time
#print axioms Decimation.pad_space
#print axioms Decimation.forget_pad
#print axioms Decimation.forget_law
#print axioms Decimation.expand_forget
#print axioms Decimation.expanded_cont

end FiveBox
end YMCS.Marked.FiniteLevel
