import CorrelTransfer
/-!
# Double all site counts and preserve the lifted node fractions exactly
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {R : ℝ} {n : ℕ}

def twiceCount (i : ℕ+) : ℕ+ := ⟨2*i.val,Nat.mul_pos (by decide) i.pos⟩

lemma twice_even {N : Shape} (h : ∀ i, 2 ≤ (N i).val) :
    EvenBox (fun i => twiceCount (N i)) := by
  intro i
  refine ⟨(N i).val - 2,?_⟩
  change 2*(N i).val = endIndex _ + 1
  have := h i
  unfold endIndex
  omega

def correction (_h : 0 < R) (g : Mesh R) := R / (g.a * (g.ref.val:ℝ))

def doubleGrid (h : 0 < R) (g : Mesh R) : Mesh R where
  a := (g.a/2)*correction h g
  pos := by unfold correction; have := g.pos; have := g.ref.pos; positivity
  sides := fun i => twiceCount (g.sides i)
  counts := fun i => by
    change 2 ≤ 2*(g.sides i).val
    have := g.counts i
    omega
  ref := twiceCount g.ref
  ref_count := by
    change 2 ≤ 2*g.ref.val
    have := g.ref_count
    omega
  nearest := by
    have := g.pos
    have := g.ref.pos
    have e : g.a/2 * correction h g * (twiceCount g.ref).val = R := by
      change g.a/2 * correction h g * ((2*g.ref.val:ℕ):ℝ) = R
      rw [correction,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    rw [e,sub_self,abs_zero]
    unfold correction
    positivity

def doubled (h : 0 < R) (o : Observation R n) : Observation R n where
  grid := doubleGrid h o.grid
  node := fun j i => ((2*(o.node j i).val:ℕ) : ZMod (2*(o.grid.sides i).val))
  turns := o.turns

lemma double_even (h : 0 < R) (o : Observation R n) : even (doubled h o) :=
  ⟨twice_even o.grid.counts,twice_even (N:=Torus.cube o.grid.ref) (fun _ => o.grid.ref_count)⟩

lemma double_sample (h : 0 < R) (o : Observation R n) :
    (sample (doubled h o)).2 = (sample o).2 := by
  funext j i
  have a := ZMod.val_lt (o.node j i)
  change (((((2*(o.node j i).val:ℕ) : ZMod (2*(o.grid.sides i).val))).val:ℝ) /
    ((2*(o.grid.sides i).val:ℕ):ℝ) + _) = _
  rw [ZMod.val_natCast_of_lt (by omega),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

lemma double_period (h : 0 < R) (o : Observation R n) (i : Axis) :
    lengths (doubled h o).grid i = lengths o.grid i * correction h o.grid := by
  change o.grid.a/2 * correction h o.grid * ((2*(o.grid.sides i).val:ℕ):ℝ) =
    o.grid.a * (o.grid.sides i).val * _
  push_cast
  ring

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.twice_even
#print axioms SiteCut.MomentCap.double_even
#print axioms SiteCut.MomentCap.double_sample
#print axioms SiteCut.MomentCap.double_period

end FiveBox
end YMCS.Marked.FiniteLevel
