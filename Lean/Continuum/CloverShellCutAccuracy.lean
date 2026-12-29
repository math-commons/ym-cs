import CloverShellCutTwo
/-! Only logarithmically many unit slices are needed to preserve the physically rescaled diagonal, with error at most linear in the spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

def depth (a : ℝ) := ⌈-128 * Real.log a⌉₊

lemma depth_bound (p : 0 < a) : rate^(depth a) ≤ a^4 := by
  have h : -128 * Real.log a ≤ (depth a:ℝ) := Nat.le_ceil _
  rw [rate,← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp (((4:ℕ):ℝ) * Real.log a) := Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = a^4 := by rw [Real.exp_nat_mul,Real.exp_log p]

def reducedFirst (k : ℤ) (r : Mesh 1) := cutFirst k (depth r.a) r

theorem linear_error (k : ℤ) (h : L ∈ sizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in approach thermalNode L,
      |firstReal k r - reducedFirst k r| ≤ C*r.a := by
  obtain ⟨A,D,v⟩ := both_bands k h
  have t := add_pos (amplitude_pos A) (amplitude_pos D)
  refine ⟨_,t,?_⟩
  filter_upwards [v] with o b
  apply le_of_mul_le_mul_right _ (pow_pos o.pos 3)
  refine (cut_first_error b (depth o.a)).trans
    ((mul_le_mul_of_nonneg_left (depth_bound o.pos) t.le).trans_eq ?_)
  ring

theorem cut_limit (k : ℤ) (h : L ∈ sizes) :
    Tendsto (fun r => firstReal k r - reducedFirst k r) (approach thermalNode L) (𝓝 0) := by
  obtain ⟨C,_,v⟩ := linear_error k h
  have t := (spacing L).const_mul C
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  simpa only [Real.norm_eq_abs] using v

theorem cut_iff (k : ℤ) : FirstEstimate k ↔
    ∀ L ∈ sizes, ∃ z : ℝ, Tendsto (reducedFirst k) (approach thermalNode L) (𝓝 z) := by
  constructor
  · intro h L p
    obtain ⟨z,t⟩ := h L p
    have w := t.sub (cut_limit k p)
    simp only [sub_sub_cancel,sub_zero] at w
    exact ⟨z,w⟩
  intro h L p
  obtain ⟨z,t⟩ := h L p
  have w := (cut_limit k p).add t
  simp only [sub_add_cancel,zero_add] at w
  exact ⟨z,w⟩

end Unpaired

end YMCS.Marked.Shell
end
