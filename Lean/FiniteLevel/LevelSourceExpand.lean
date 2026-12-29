import LevelSourceLocal
/-!
# Retaining each support under stationary Taylor subtraction
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
def remainder (q : Vec ι) (a : α) (Y : Vec ι) :=
  rest (T.f a) q (q + mask (T.S a) Y)

def expand (hq : ‖q‖ ≤ r) : Blocks ι α r where
  S := T.S
  some := T.some
  B := T.B
  nn a := (T.ctrl a).nn
  f := remainder T q
  reg a Y hy := by
    have n := (T.ctrl a).pos
    have hb : ‖mask (T.S a) Y‖ ≤ 2*r := bounded (by positivity) (fun i _ => hy i)
    have h : q + mask (T.S a) Y ∈ Metric.ball q (3*r) := by
      rw [Metric.mem_ball,dist_eq_norm_sub,add_sub_cancel_left]
      linarith
    have d : AnalyticAt ℂ (fun y => q + mask (T.S a) y) Y :=
      analyticAt_const.add ((mask (T.S a)).analyticAt _)
    exact ((T.ctrl a).regular hq h).comp (f:=fun y => q + mask (T.S a) y) d
  dep a X Y e := by
    have h : mask (T.S a) X = mask (T.S a) Y := by
      funext i
      rw [support,support]
      split
      · exact e _ ‹_›
      · rfl
    rw [remainder,remainder,h]
  quad a Y hy b hb h := by
    have n := (T.ctrl a).pos
    exact ((T.ctrl a).second hq
      (bounded (S:=T.S a) (Y:=Y) (by positivity) (fun i _ => hy i))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bounded hb h) _)
          (T.ctrl a).nn)

theorem reassemble (q : Vec ι) (a : α) (Y : Vec ι) :
    T.f a Y = T.f a q + fderiv ℂ (T.f a) q (mask (T.S a) (Y-q)) +
      remainder T q a (Y-q) := by
  have e : T.f a (q + mask (T.S a) (Y-q)) = T.f a Y := by
    apply T.dep
    intro i hi
    rw [Pi.add_apply,support,if_pos hi,Pi.sub_apply,add_sub_cancel]
  rw [remainder,rest,e,add_sub_cancel_left]
  ring

#print axioms expand
#print axioms reassemble

end Source

end YMCS.Level.PureGuard
