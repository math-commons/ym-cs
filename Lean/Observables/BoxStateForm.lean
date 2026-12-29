import BoxPositiveLimit

/-!
# The positive semidefinite inner product on finite linear combinations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace

structure StateWord where
  count : ℕ
  data : Plan count
  upper : Upper data

def kernel (l : ℕ) (x y : StateWord) := gram l x.data y.data

theorem kernel_pos (z : Scalar l r) (W : ι → StateWord) :
    formPositive (fun i j => kernel l (W i) (W j)) :=
  reflection_positive z (fun i => (W i).data) (fun i => (W i).upper)

lemma adjoint (z : Scalar l r) (x y : StateWord) :
    kernel l y x = conj (kernel l x y) :=
  adjoint_entry (kernel_pos z ![x,y]) 0 1

abbrev Combinations := StateWord →₀ ℂ

def sesq (l : ℕ) (f g : Combinations) :=
  f.sum fun x v => g.sum fun y w => conj v * w * kernel l y x

lemma sesq_nonneg (z : Scalar l r) (f : Combinations) : 0 ≤ sesq l f f := by
  have h := kernel_pos z (fun i : f.support => i.val) (fun i => f i.val)
  unfold sesq
  rw [Finsupp.sum_comm]
  refine h.trans_eq ?_
  let k := fun x y => conj (f y) * f x * kernel l x y
  calc
    _ = ∑ i : f.support, ∑ j : f.support, k i.val j.val := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold k;ring
    _ = ∑ i ∈ f.support, ∑ j ∈ f.support, k i j := by
      have a (i) : ∑ j : f.support, k i j.val = ∑ j ∈ f.support, k i j :=
        sum_attach _ _
      simp only [a]
      exact sum_attach f.support (fun i => ∑ j ∈ f.support, k i j)
    _ = _ := rfl

abbrev core (z : Scalar l r) : PreInnerProductSpace.Core ℂ Combinations where
  inner := sesq l
  conj_inner_symm f g := by
    unfold sesq
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,map_mul,starRingEnd_self_apply,← adjoint z]
    simp only [mul_comm]
  add_left f g j := by
    unfold sesq
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left f g j := by
    unfold sesq
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg f := (Complex.nonneg_iff.mp (sesq_nonneg z f)).1


lemma basis_inner (l : ℕ) (x y : StateWord) :
    sesq l (Finsupp.single x 1) (Finsupp.single y 1) = kernel l y x := by
  simp [sesq,Finsupp.sum_single_index]

#print axioms kernel_pos
#print axioms adjoint
#print axioms sesq_nonneg
#print axioms basis_inner

end YMCS.Marked.InfiniteBox
