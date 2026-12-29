import CrossLayer

/-!
# A finite variational bound for the complex determinant

Repeat a continuous observable on the spatial links of one plane
through every level. No positivity is imposed on the observable.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist
variable {N : Shape} {β : ℝ} {k : ℤ} {d : ℕ}
variable {e : (N 2).val = d+1} {F G : Field N → ℝ}

def copyLayer (X : Links N) : Field N := fun a =>
  if h : a.2.val < 2 then X ((a.1 0,a.1 1),⟨a.2.val,h⟩) else 1

lemma copy_layer_cont (N : Shape) : Continuous (copyLayer (N:=N)) := by
  refine continuous_pi fun a => ?_
  by_cases h : a.2.val < 2
  · simp only [copyLayer,dif_pos h]
    exact continuous_apply _
  simp only [copyLayer,dif_neg h]
  exact continuous_const

def moveLayer (N : Shape) (t : ZMod (N 2).val) : Site N := Pi.single 2 t

lemma layer_address (e : (N 2).val = d+1) (i : Fin (d+1)) (x : Site N) (h : x 2 = 0) :
    Plane.point e ((x 0,x 1),i) = addr (moveLayer N (Plane.clock e i)) x := by
  change _ = x + Pi.single 2 (Plane.clock e i)
  funext j
  fin_cases j <;> simp [Plane.point,Plane.join,h]

lemma read_copy (e : (N 2).val = d+1) (s : PlaneRead F) (U : Field N) (i : Fin (d+1)) :
    F (copyLayer (Plane.links e U i)) = F (slide (moveLayer N (Plane.clock e i)) U) := by
  apply s
  intro x h a b
  have l : a.val < 2 := by fin_cases a <;> first | decide | exact (b rfl).elim
  simp only [copyLayer,dif_pos l,Plane.links,layer_address e i x h,slide]
  rfl

lemma layer_origin (e : (N 2).val = d+1) (s : PlaneRead F) (U : Field N) :
    F (copyLayer (Plane.links e U 0)) = F U := by
  rw [read_copy e s,slice_zero]
  apply congrArg F
  funext a
  simp [slide,addr,moveLayer]

def planeSum (F : Field N → ℝ) (U : Field N) :=
  ∑ t : ZMod (N 2).val, F (slide (moveLayer N t) U)

lemma plane_sum_cont (c : Continuous F) : Continuous (planeSum F) :=
  continuous_finsetSum _ fun _ _ => c.comp (continuous_pi fun _ => continuous_apply _)

lemma layer_sum (e : (N 2).val = d+1) (s : PlaneRead F) (U : Field N) :
    (∑ i, F (copyLayer (Plane.links e U i))) = planeSum F U := by
  refine Fintype.sum_equiv (Plane.clock e) _ _ ?_
  exact read_copy e s U

theorem plane_tilt (p : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val) (c : Continuous F)
    (s : PlaneRead F) :
    Real.exp (((N 2).val:ℝ) * readReal β k F) ≤
      readReal β k (fun U => Real.exp (planeSum F U)) := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (N 2).pos.ne'
  have a := layer_repeat p k h e (c.comp (copy_layer_cont N))
  have b : ((N 2).val:ℝ) = (d:ℝ)+1 := by exact_mod_cast e
  rw [b]
  simpa only [Function.comp_apply,layer_origin e s,layer_sum e s] using a

end YMCS.Marked.XJ.Match.Cross.Gram.Board
