import CurlConvolution
import LoopMarkedCoverGrid
import WilsonGrid
/-!
# Counting the folded shells on any periodic grid
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum (gap)
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

def radius (x y : Site N) := ∑ i, (offset x y i).natAbs

theorem radius_eq (x y : Site N) : (radius x y : ℝ) = gap x y := by
  rw [gap,dist_comm]
  change _ = |(1:ℝ)| * YMCS.Ward.Path.length y x
  simp [YMCS.Ward.Path.length,radius]

theorem split_radius (x y : Site N) :
    radius x y = (offset x y 0).natAbs + (offset x y 1).natAbs + (offset x y 2).natAbs := by
  simp [radius,Axis,Fin.sum_univ_succ,add_assoc]

lemma count_shell (x : Site N) (n : ℕ) :
    #{y : Site N | radius x y = n} ≤ 8 * (n+1)^2 := by
  let S := univ.filter (fun y => radius x y = n)
  have h (y : S) : radius x y.val = n := (mem_filter.mp y.property).2
  let f : S → (Axis → Bool) × Fin (n+1) × Fin (n+1) :=
    fun y => (fun i => decide (offset x y.val i < 0),
      ⟨(offset x y.val 0).natAbs,by have := h y; rw [split_radius] at this; omega⟩,
      ⟨(offset x y.val 1).natAbs,by have := h y; rw [split_radius] at this; omega⟩)
  have k : Function.Injective f := by
    intro y z e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    obtain ⟨q,r⟩ := Prod.mk.inj q
    have a := congrArg Fin.val q
    have b := congrArg Fin.val r
    dsimp only at a b
    have c := (h y).trans (h z).symm
    rw [split_radius,split_radius] at c
    apply Subtype.ext
    apply WilsonFree.offset_inj x
    funext i
    have u := congrFun p i
    simp only [decide_eq_decide] at u
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] at * <;> omega
  have d := Fintype.card_le_of_injective f k
  rw [Fintype.card_coe] at d
  simpa [S,Fintype.card_fun,Axis,pow_two,mul_assoc] using d

theorem by_shell (x : Site N) (g : ℝ → ℝ) (nn : ∀ a, 0 ≤ a → 0 ≤ g a) :
    ∑ y, g (gap x y) ≤
      ∑ n ∈ univ.image (radius x), 8 * ((n:ℝ)+1)^2 * g n := by
  simp_rw [← radius_eq]
  rw [← sum_fiberwise_of_maps_to' (s:=univ) (t:=univ.image (radius x)) (g:=radius x)
    (fun y hy => mem_image_of_mem _ hy) (fun n => g n)]
  refine sum_le_sum fun n _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_shell x n) (nn _ (by positivity))

#print axioms count_shell
#print axioms by_shell

end YMCS.CloverTail.Spatial
end
