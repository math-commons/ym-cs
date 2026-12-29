import SignedFiveSquare
/-! Represent any bounded complex patch by four ordinary masks without changing its support. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


structure Box (r : ℕ) (F : Field N → ℂ) : Prop where
  meas : Measurable F
  small : ∀ U, ‖F U‖ ≤ 1
  localize : ∀ U V, (∀ x : Site N, ∀ i : Axis, (∀ d : Axis, (x d).val < r) →
    U (x,i) = V (x,i)) → F U = F V

def unpack (U : Input) : Field N := fun z => U (fun j => (z.1 j).val,z.2)

lemma unpack_input (U : Field N) : unpack (input U) = U := by
  funext z
  simp [unpack,input]

lemma unpack_meas : Measurable (unpack (N := N)) := by
  unfold unpack
  fun_prop

def coord (j : Fin 4) (z : ℂ) : ℝ := ![z.re,-z.re,z.im,-z.im] j
def weights : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

lemma weight_sum : ∑ i, ‖weights i‖ = 4 := by
  simp [weights,Fin.sum_univ_four]
  norm_num

lemma coord_le (j : Fin 4) (z : ℂ) : coord j z ≤ ‖z‖ := by
  have a := abs_le.mp (Complex.abs_re_le_norm z)
  have b := abs_le.mp (Complex.abs_im_le_norm z)
  fin_cases j <;> simp [coord] <;> linarith

def mask (h : Box r F) (j : Fin 4) : Probe where
  f U := max (coord j (F (unpack U))) 0
  meas := by
    have a := h.meas.comp unpack_meas
    have b : Measurable (fun z => coord j z) := by
      fin_cases j <;> simp [coord] <;> fun_prop
    exact (b.comp a).max measurable_const
  pos _ := le_max_right _ _
  hi U := max_le ((coord_le _ _).trans (h.small _)) zero_le_one

lemma mask_local (h : Box r F) (j : Fin 4) (d : Axis) : block r d (mask h j) := by
  intro U V e
  have a : F (unpack U) = F (unpack V) := h.localize _ _ fun x i b =>
    e (fun t => (x t).val) i (b d).le (fun _ => b d)
  simp only [mask,a]

lemma joined_coords (z : ℂ) :
    ∑ j, weights j * (max (coord j z) 0 : ℝ) = z := by
  have a (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with e|e
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)];ring
    rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_zero]
  apply Complex.ext <;> simp [Fin.sum_univ_four,weights,coord,Complex.mul_re,Complex.mul_im] <;>
    linarith [a z.re,a z.im]

lemma four_masks (h : Box r F) (U : Field N) :
    pieces (fun _ => 0) weights (mask h) U = F U := by
  have y : slide 0 U = U := by funext i; simp [slide,addr]
  simpa only [pieces,Unpaired.patch,y,mask,unpack_input] using joined_coords (F U)

theorem crude (k : ℤ) (h : L ∈ sizes) {w : Mesh 1 → ℕ} (a : narrow L w) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ F : Field o.sides → ℂ, Box (w o) F →
      ‖expectation (beta 1 o.a) k F‖ ≤ 4 * Real.exp 1 := by
  obtain ⟨_,_,g⟩ := local_decomposition k h a zero_lt_one
  filter_upwards [g] with o u F f
  have t := u 4 (fun _ => 0) weights (mask f) (mask_local f) F 0 le_rfl
    (integ _ _ f.meas f.small) (fun U => by rw [four_masks,sub_self,norm_zero])
  simpa only [zero_mul,add_zero,weight_sum] using t

end YMCS.Marked.Shell.LocalPhase
end
