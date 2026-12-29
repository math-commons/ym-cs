import LevelStationReal
/-!
# One quadratic family for all analytic terms and all one-site fees
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
def combined (s : Small u v r C η) (hr : 0 < r) : Weak.Terms ι (α ⊕ ι) Colour.Triple r where
  S := Sum.elim T.S (fun i => {i})
  some := by
    rintro (a|i)
    · exact T.some a
    · exact singleton_nonempty _
  B := Sum.elim (fun a => 4*T.B a) (fun _ => price C η)
  nn := by
    rintro (a|i)
    · exact mul_nonneg (by norm_num) (T.nn a)
    have h := s.nn
    have k := zero_le_one.trans s.cap.1
    change 0 ≤ price C η
    unfold price
    positivity
  f := Sum.elim (fun a x => T.f a (trim u v hr x)) (fun i x => Cut.fee three (path u v hr i) (x i))
  meas := by
    rintro (a|i)
    · exact measured T s hr a
    exact (measurable_fee three (path u v hr i)).comp (measurable_pi_apply i)
  dep := by
    rintro (a|i) X Y eq
    · apply T.dep a
      intro i hi
      exact congrArg (fun x => offset (path u v hr i) (Weak.cut r x)) (eq i hi)
    exact congrArg (Cut.fee three (path u v hr i)) (eq i (mem_singleton_self i))
  quad := by
    rintro (a|i) X hx b hb h
    · change ‖T.f a (trim u v hr X)‖ ≤ 4*T.B a*b^2
      refine (T.quad a _ (trim_le s hr X) (2*b) (by linarith) ?_).trans_eq (by ring)
      intro i hi
      rw [trim_eq u v hr X hx]
      exact (s.move_le hr _ i).trans (mul_le_mul_of_nonneg_left (h i hi) zero_le_two)
    exact charge three hr s.cap (s.size i) s.small _ hb (h i (mem_singleton_self i))

#print axioms combined

end Station

end YMCS.Level.PureGuard
