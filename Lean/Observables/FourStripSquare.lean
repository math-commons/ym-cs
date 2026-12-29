import FourStripStationary

/-!
# The full crossed sum is the squared norm of a sum of signed pair vectors
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

def weighted (u : Fin m → ℂ) (V : Fin m → Fin m → E) :=
  ∑ a, ∑ b, (u a*conj (u b)) • V a b

def overlap (V : Fin m → Fin m → E) (i j : Idx m) := ⟪V j.2 i.2,V i.1 j.1⟫_ℂ

lemma match_overlap (M : Grid m) (V : Fin m → Fin m → E) (i j : Fin m) :
    block M (overlap V) i j = ⟪weighted (M j) V,weighted (M i) V⟫_ℂ := by
  simp only [block,contract,overlap,coeff,Fintype.sum_prod_type,weighted,inner_sum,sum_inner,
    inner_smul_left,inner_smul_right,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  simp only [map_mul,starRingEnd_self_apply]
  ring

lemma norm_total (M : Grid m) (V : Fin m → Fin m → E) :
    (∑ i, ∑ j, block M (overlap V) i j).re = ‖∑ i, weighted (M i) V‖^2 := by
  rw [← Crossing.self_real]
  simp only [match_overlap,inner_sum,sum_inner]

def linear (u : Fin m → ℂ) (X : Fin m → E) := ∑ i, u i • X i

lemma inner_linear (X Y : Fin m → E) (u v : Fin m → ℂ) :
    ⟪linear v Y,linear u X⟫_ℂ = contract u v (fun i j => ⟪Y j,X i⟫_ℂ) := by
  simp only [linear,contract,inner_sum,sum_inner,inner_smul_left,inner_smul_right,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma weighted_test (V : Fin m → Fin m → E) (u : Fin m → ℂ) (x : E) :
    ⟪x,weighted u V⟫_ℂ = contract u u (fun i j => ⟪x,V i j⟫_ℂ) := by
  simp only [weighted,contract,inner_sum,inner_smul_right]

#print axioms match_overlap
#print axioms norm_total
#print axioms inner_linear
#print axioms weighted_test

end YMCS.Marked.InfiniteBox.FourStrip
