import CylinderPositive

/-!
# The positive semidefinite form on cylinder words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Word (S : Base) where
  count : ℕ
  data : Plan count
  upper : Forward S.x S.y data

def kernel (l : ℕ) (x y : Word S) := gram S l x.data y.data

theorem kernel_pos (l : ℕ) (W : ι → Word S) :
    formPositive (fun i j => kernel l (W i) (W j)) :=
  positive l (fun i => (W i).data) (fun i => (W i).upper)

lemma adjoint (l : ℕ) (x y : Word S) :
    kernel l y x = conj (kernel l x y) :=
  adjoint_entry (kernel_pos l ![x,y]) 0 1

abbrev Combinations (S : Base) := Word S →₀ ℂ

def sesq (l : ℕ) (f g : Combinations S) :=
  f.sum fun x v => g.sum fun y w => conj v * w * kernel l y x

lemma sesq_nonneg (l : ℕ) (f : Combinations S) : 0 ≤ sesq l f f := by
  have h := kernel_pos l (fun i : f.support => i.val) (fun i => f i.val)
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

abbrev core (l : ℕ) : PreInnerProductSpace.Core ℂ (Combinations S) where
  inner := sesq l
  conj_inner_symm f g := by
    unfold sesq
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,map_mul,starRingEnd_self_apply,← adjoint l]
    simp only [mul_comm]
  add_left f g j := by
    unfold sesq
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left f g j := by
    unfold sesq
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg f := (Complex.nonneg_iff.mp (sesq_nonneg l f)).1


lemma basis_inner (l : ℕ) (x y : Word S) :
    sesq l (Finsupp.single x 1) (Finsupp.single y 1) = kernel l y x := by
  simp [sesq,Finsupp.sum_single_index]

#print axioms kernel_pos
#print axioms adjoint
#print axioms sesq_nonneg
#print axioms basis_inner

end YMCS.Marked.InfiniteBox.Cylinder
