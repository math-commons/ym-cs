import CloverShellSubOrbit
/-! Translate each row back to the origin, then count the possible nonzero entries in the finite window. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}

lemma window_pair (β : ℝ) (A : Finset (Site N)) (b : Continuous f) (c : Continuous h) :
    pairing β (windowSum A f) h = ∑ u ∈ A, pairing β (push u f) h := by
  have t (u : Site N) (_ : u ∈ A) :
      Integrable (fun U => density β 0 U * (push u f U * conj (h U))) (prior N) :=
    weighted (show Continuous (fun U => push u f U * conj (h U)) from
      (push_cont u b).mul c.star) _ _
  simp only [pairing,windowSum,expectation,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ t,Finset.sum_div]

lemma window_row (g : 0 ≤ β) (c : Projects S β f h)
    (d : Few S D₀ (fun U => f U-h U)) (A : Finset (Site N)) (v : Site N) :
    let r := fun U => f U-h U
    ‖pairing β (windowSum A r) (push v r)‖ ≤ D₀.card * power β r := by
  intro r
  have b : Continuous r := c.src.sub c.dst
  rw [window_pair β A b (push_cont v b)]
  simp only [push_pair β b]
  have z (u : Site N) (e : u-v ∉ D₀) : pairing β (push (u-v) r) r = 0 :=
    absent c (d _ e)
  let G := A.filter (fun u => u-v ∈ D₀)
  rw [← sum_subset (filter_subset (fun u => u-v ∈ D₀) A)
    (fun u a e => z u (fun t => e (mem_filter.mpr ⟨a,t⟩)))]
  have y : G.card ≤ D₀.card :=
    card_le_card_of_injOn (fun u => u-v) (fun _ e => (mem_filter.mp e).2)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => push_pair_bound g b (u-v)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) (power_nn β r)

end YMCS.Marked.Shell
end
