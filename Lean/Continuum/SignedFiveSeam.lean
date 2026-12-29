import SignedFiveLength
/-! On a periodic box the second copy in a two-term expansion is the actual time reflection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


def node (N : Shape) (x : Index) : Site N := fun j => (x j : ZMod (N j).val)

lemma flip_cast {s x b : ℕ} [NeZero s] (e : s = 2*(r+1)) (a : x+b ≤ r) :
    ((r+1+(r-x-b):ℕ) : ZMod s) = -(x : ZMod s) - 1 - b := by
  have v := congrArg (Nat.cast : ℕ → ZMod s)
    (show r+1+(r-x-b)+x+1+b = s by omega)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at v
  linear_combination v

lemma vertex_flip (e : (N 2).val = 2*(r+1)) (x : Index) (i : Axis)
    (a : x 2 ≤ r) (b : i = 2 → x 2 < r) :
    node N (atRow r 0 true 2 x i) =
      if i = 2 then reflectSite (node N x) - Pi.single 2 1 else reflectSite (node N x) := by
  funext d
  by_cases z : d = 2
  · subst d
    by_cases t : i = 2
    · subst i
      simpa only [node,atRow,if_true,mul_zero,zero_add,one_mul,Pi.sub_apply,Pi.single_eq_same,
        reflectSite,Reversal.rev,Half.mirror,Nat.cast_one] using
        flip_cast (r:=r) (x:=x 2) (b:=1) e (b rfl)
    simpa only [node,atRow,if_true,if_neg t,mul_zero,zero_add,one_mul,reflectSite,
      Reversal.rev,Half.mirror,Nat.cast_zero,sub_zero,Nat.sub_zero] using
      flip_cast (r:=r) (x:=x 2) (b:=0) e (by omega)
  split <;> simp only [atRow,node,Pi.sub_apply,Pi.single_eq_of_ne z,reflectSite,Reversal.rev,
    Half.mirror,if_neg z] <;> abel

lemma view_flip (e : (N 2).val = 2*(r+1)) (U : Field N) (x : Index) (i : Axis)
    (a : x 2 ≤ r) (b : i = 2 → x 2 < r) :
    view r 0 true 2 (input U) (x,i) = input (reflectField U) (x,i) := by
  change (if true = true ∧ i = 2 then (U (node N (atRow r 0 true 2 x i),i))⁻¹
          else U (node N (atRow r 0 true 2 x i),i)) = reflectField U (node N x,i)
  rw [vertex_flip e x i a b]
  by_cases t : i = 2
  · subst i
    simp [LinkRP.time]
  simp [t,LinkRP.space _ _ t]

lemma expand_one (e : (N 2).val = 2*(r+1)) {f : Probe} (h : block r 2 f) (U : Field N) :
    (expand r 2 1 f).f (input U) = f.f (input U) * f.f (input (reflectField U)) := by
  have l : view r 0 false 2 (input U) = input U := by
    funext a
    have p : atRow r 0 false 2 a.1 a.2 = a.1 := by
      funext j
      simp [atRow]
    simp [view,p]
  simp only [expand,prod_range_one,l,h _ _ (view_flip e U)]

end YMCS.Marked.Shell.LocalPhase
end
