import LoopTimeBarGlue
/-!
# Positive forms across any axis with uncontracted boundary indices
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

variable {ι : Type} [Fintype ι]
variable (c : Cut N) (a : EvenBox N) (b : 1 ≤ β)
variable (F : ι → Field N → ℂ) (t : ∀ i, Continuous (F i)) (q : ∀ i, NearSide c (F i))
include a b q t in
lemma weighted {u : Field N → ℝ} (g : Continuous u) (r : Boundary c u)
    (s : ∀ U, 0 ≤ u U) :
    LinkRP.formPositive (fun i j =>
      expectation β l (fun U => u U * (conj (F j (c.mirror U)) * F i U))) := by
  intro z
  let H := fun i j (U : Field N) => z i * conj (z j) *
    (u U * (conj (F j (c.mirror U)) * F i U))
  have d₀ (i j) : Continuous (H i j) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp g).mul
      ((Complex.continuous_conj.comp ((t j).comp c.mirror_cont)).mul (t i)))
  have p (i j) : z i * conj (z j) *
      expectation β l (fun U => u U * (conj (F j (c.mirror U)) * F i U)) =
      expectation β l (H i j) :=
    (Half.factor_out _ _ _ _).symm
  have k (i) := LinkRP.sum_mean β l (H i) (d₀ i)
  simp only [p,k]
  rw [LinkRP.sum_mean β l _ (fun i => continuous_finsetSum _ (fun j _ => d₀ i j))]
  let f := fun U => ∑ i, z i * F i U
  have d : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (t i)
  have h : NearSide c f := by
    intro B U V
    exact sum_congr rfl fun i _ => congrArg (z i * ·) (q i B U V)
  refine (reflection _ a b l d h g r s).trans_eq ?_
  apply congrArg (expectation β l)
  funext U
  unfold f
  rw [mul_comm (conj _),sum_mul]
  simp only [map_sum,map_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold H
  ring


include a b q t in
lemma plain :
    LinkRP.formPositive (fun i j =>
      expectation β l (fun U => conj (F j (c.mirror U)) * F i U)) := by
  simpa only [Complex.ofReal_one,one_mul] using weighted (l:=l) c a b F t q
    (u:=fun _ => 1) continuous_const (fun _ _ _ => rfl) (fun _ => zero_le_one)

end Bar

#print axioms Bar.weighted
#print axioms Bar.plain

end YMCS.Torus.WilsonLoop.Time
