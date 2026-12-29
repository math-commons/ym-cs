import LoopTimeMixedShift
/-!
# The finite site form controls a Wilson insertion on arbitrary half-space functions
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

variable {ι : Type} [Fintype ι]
section
variable {β : ℝ} {n : ℕ} (e : (N 2).val = endIndex n + 1)
variable (a : EvenBox N) (b : 1 ≤ β)
variable (F : ι → Field N → ℂ) (t : ∀ i, Continuous (F i)) (q : ∀ i, NearSide (origin e) (F i))

include a b q t in
lemma weighted {u : Field N → ℝ} (g : Continuous u) (r : Boundary (origin e) u)
    (s : ∀ U, 0 ≤ u U) :
    LinkRP.formPositive (fun i j =>
      expectation β l (fun U => u U * (conj (F j ((origin e).mirror U)) * F i U))) := by
  intro z
  let H := fun i j (U : Field N) => z i * conj (z j) *
    (u U * (conj (F j ((origin e).mirror U)) * F i U))
  have c (i j) : Continuous (H i j) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp g).mul
      ((Complex.continuous_conj.comp ((t j).comp (origin e).mirror_cont)).mul (t i)))
  have p (i j) : z i * conj (z j) *
      expectation β l (fun U => u U * (conj (F j ((origin e).mirror U)) * F i U)) =
      expectation β l (H i j) :=
    (Half.factor_out _ _ _ _).symm
  have k (i) := LinkRP.sum_mean β l (H i) (c i)
  simp only [p,k]
  rw [LinkRP.sum_mean β l _ (fun i => continuous_finsetSum _ (fun j _ => c i j))]
  let f := fun U => ∑ i, z i * F i U
  have d : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (t i)
  have h : NearSide (origin e) f := by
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


end

variable {i : Index} (h : 1 ≤ beta 1 i.2.a)
variable (F : ι → SiteField i → ℂ) (q : ∀ j, XJ.Early (split i) (F j))

include h q in
theorem site_positive :
    LinkRP.formPositive (fun x y => site l i (F y) (F x)) := by
  simpa only [Complex.ofReal_one,one_mul,site] using
    weighted (l:=l) (period i) (cube_even _ _) h F (fun j => (q j).1)
      (fun j => early_near _ _ (q j)) (u:=fun _ => 1) continuous_const
      (fun _ _ _ => rfl) (fun _ => zero_le_one)

def attach (i : Index) (v : Spatial (Bath.volume i)) (f : SiteField i → ℂ) :=
  fun U => (insertion v 0).fn U * f U

lemma site_minus (l : ℕ) (v : Spatial (Bath.volume i)) {f g : SiteField i → ℂ}
    (p : Continuous f) (r : Continuous g) :
    site l i f g - site l i (attach i v f) (attach i v g) =
      expectation (beta 1 i.2.a) (l:ℤ)
        (fun U => defect v U * (conj (f ((origin (period i)).mirror U)) * g U)) := by
  have c {f g : SiteField i → ℂ} (p : Continuous f) (r : Continuous g) :
      Continuous (fun U => conj (f ((origin (period i)).mirror U)) * g U) :=
    (Complex.continuous_conj.comp (p.comp (origin _).mirror_cont)).mul r
  unfold site
  rw [minus_mean _ _ (c p r) (c (f:=attach i v f) (g:=attach i v g) ((insertion v 0).cont.mul p) ((insertion v 0).cont.mul r))]
  refine congrArg (expectation _ _) (funext fun U => ?_)
  simp only [attach,defect,mirrored_value,neg_zero,map_mul,insertion_real,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.mul_conj']
  ring

include h q in
theorem site_contract (v : Spatial (Bath.volume i)) :
    LinkRP.formPositive (fun x y =>
      site l i (F y) (F x) - site l i (attach i v (F y)) (attach i v (F x))) := by
  simp_rw [fun x y => site_minus l v (q x).1 (q y).1]
  exact weighted (period i) (cube_even _ _) h F (fun j => (q j).1)
    (fun j => early_near _ _ (q j)) (defect_cont _) (defect_boundary _ _) (defect_nonnegative _)

end Mixed

#print axioms Mixed.weighted
#print axioms Mixed.site_positive
#print axioms Mixed.site_minus
#print axioms Mixed.site_contract

end YMCS.Torus.WilsonLoop.Time
