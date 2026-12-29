import PackSeries
/-!
# At most three times six to the rank distinct exponent labels
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

abbrev Cell (r p : ℕ) := Fin r × Fin p
abbrev Code (r p : ℕ) := Cell r p → ℕ

def wt (g : Code r p) := ∑ i, (i.2.val+1)*g i
def labels (r p : ℕ) := Fintype.piFinset (fun _ : Cell r p => range (p+1))
def layer (r p : ℕ) := (labels r p).filter (fun g => wt g = p)
def limit (r p : ℕ) := 2^r * 3^p

lemma mem_layer {g : Code r p} (h : wt g = p) : g ∈ layer r p := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩
  intro i
  apply mem_range.mpr
  have w : (i.2.val+1)*g i ≤ wt g :=
    single_le_sum (f:=fun j : Cell r p => (j.2.val+1)*g j)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Nat.add_mul,Nat.one_mul] at w
  omega

lemma series (r p : ℕ) :
    ∑ g ∈ labels r p, ((1:ℝ)/3)^wt g ≤ 2^r := by
  have a : ∑ g ∈ labels r p, ((1:ℝ)/3)^wt g =
      ∏ i : Cell r p, partialSum p i.2 := by
    unfold labels partialSum
    rw [prod_univ_sum (fun _ : Cell r p => range (p+1))
      (fun i a => rho i.2 ^ a)]
    apply sum_congr rfl
    intro g _
    simp only [rho,← pow_mul,prod_pow_eq_pow_sum,wt]
  rw [a,Fintype.prod_prod_type]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s:=(univ : Finset (Fin r))) (f:=fun _ => ∏ i : Fin p, partialSum p i)
      (g:=fun _ => (2:ℝ)) (fun _ _ => prod_nonneg (fun i _ => partial_nn p i))
      (fun _ _ => partial_two p)

theorem count (r p : ℕ) : (layer r p).card ≤ limit r p := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun g : Code r p => ((1:ℝ)/3)^wt g)
    (show layer r p ⊆ labels r p from filter_subset _ _) (fun _ _ _ => by positivity)
  have e : ∑ g ∈ layer r p, ((1:ℝ)/3)^wt g =
      ((layer r p).card:ℝ)*(1/3)^p := by
    rw [sum_congr (s₂:=layer r p) (g:=fun _ => ((1:ℝ)/3)^p) rfl
      (fun _ m => by rw [(mem_filter.mp m).2]),sum_const,nsmul_eq_mul]
  have b := a.trans (series _ _)
  rw [e,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
  unfold limit
  exact_mod_cast b

#print axioms mem_layer
#print axioms series
#print axioms count
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
