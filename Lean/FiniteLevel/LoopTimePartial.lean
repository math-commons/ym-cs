import LoopTimeStrip
import MirrorWeighted
/-!
# Expanding a cutoff on any finite set of plaquettes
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

variable {δ c t D : ℝ}

def mask (r : ℝ) (S : Finset (Place N)) : Weight N :=
  ⟨cut r S, cut_continuous r S⟩

def heavy (r : ℝ) (S : Finset (Place N)) : Weight N where
  toFun U := ∏ e ∈ S, (ramp r (SiteCut.mark true e U) : ℂ)
  continuous_toFun := continuous_finsetProd _ fun e _ =>
    Complex.continuous_ofReal.comp
      ((show Continuous (ramp r) from by unfold ramp; fun_prop).comp (mark_cont true e))

lemma mask_empty : mask r (∅ : Finset (Place N)) = 1 := by
  apply ContinuousMap.ext
  intro U
  change cut r ∅ U = 1
  simp [cut]

lemma heavy_empty : heavy r (∅ : Finset (Place N)) = 1 := by
  apply ContinuousMap.ext
  intro U
  simp [heavy]

lemma split {S T : Finset (Place N)} {e : Place N} (a : e ∉ S) (b : e ∉ T) :
    heavy r S * mask r (insert e T) = heavy r S * mask r T - heavy r (insert e S) * mask r T := by
  apply ContinuousMap.ext
  intro U
  simp only [heavy,mask,cut,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
    prod_insert a,prod_insert b]
  ring

def Marks (N : Shape) (β : ℝ) (k : ℤ) (r δ : ℝ) :=
  ∀ S : Finset (Place N), Controlled β k (δ^S.card) (heavy r S)

lemma Marks.mixed (h : Marks N β k r δ) {S T : Finset (Place N)} (p : Disjoint S T) :
    Controlled β k (δ^S.card * (1+δ)^T.card) (heavy r S * mask r T) := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    rw [mask_empty,mul_one,card_empty,pow_zero,mul_one]
    exact h S
  | @insert e T u ih =>
    obtain ⟨a,b⟩ := disjoint_insert_right.mp p
    have w := (ih b).sub (ih (disjoint_insert_left.mpr ⟨u,b⟩))
    rw [split a u,card_insert_of_notMem u]
    rw [card_insert_of_notMem a,pow_succ] at w
    rw [show δ^S.card * (1+δ)^(T.card+1) =
      δ^S.card * (1+δ)^T.card + δ^S.card*δ*(1+δ)^T.card by rw [pow_succ]; ring]
    exact w

lemma Marks.residue (h : Marks N β k r δ) (T : Finset (Place N)) :
    Controlled β k ((1+δ)^T.card-1) (mask r T - 1) := by
  induction T using Finset.induction_on with
  | empty =>
    intro L
    simp [mask_empty]
  | @insert e T u ih =>
    have v := h.mixed (show Disjoint ({e} : Finset _) T from disjoint_singleton_left.mpr u)
    rw [card_singleton,pow_one] at v
    have z := split (r:=r) (S:=∅) (notMem_empty e) u
    rw [heavy_empty,one_mul,one_mul] at z
    rw [z,sub_right_comm,card_insert_of_notMem u,
      show (1+δ)^(T.card+1)-1 = (1+δ)^T.card-1 + δ*(1+δ)^T.card by rw [pow_succ]; ring]
    exact ih.sub v

end Ribbon

#print axioms Ribbon.mask_empty
#print axioms Ribbon.heavy_empty
#print axioms Ribbon.split
#print axioms Ribbon.Marks.mixed
#print axioms Ribbon.Marks.residue

end YMCS.Torus.WilsonLoop.Time
