import SignedFiveThreshold
/-! Price the rejected outgoing face with the original vacuum-subtracted physical insertion. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}

lemma OutsideAt.physical {q : Mesh 1} {j : ℕ} (h : OutsideAt l τ k (j+4) q M)
    (a : Facial x f) (b : Forces x (MarkFlow.radius (cooling l q)) f)
    (w : Wide (Cells.fine l M)) (p : Label)
    (d : ‖Torus.center (beta 1 q.a) k q.ref p‖ ≤ beta 1 q.a)
    {y : Site (Cells.fine l M)} (g : RoomAt (root l x) (reachFace l) 3 y) :
    ‖outgoing (beta 1 q.a) k (cooling l q/τ) f (Q q.a (beta 1 q.a) k q.ref p y)‖ ≤
      24*q.a^(j+1) := by
  let J := fun U => Y (beta 1 q.a) U y p - Torus.center (beta 1 q.a) k q.ref p
  have z := beta_pos q
  have h₀ := h x f a b (fun U => J U / ((2*beta 1 q.a:ℝ):ℂ))
    (((Y_continuous _ _ _).sub continuous_const).div_const _).measurable
    (clover_max z y p d) (g.shifted_mark w z p d)
  have v : 0 < 2*beta 1 q.a := by positivity
  rw [outgoing_div,norm_div,Complex.norm_real,Real.norm_of_nonneg v.le,div_le_iff₀ v] at h₀
  change ‖outgoing _ _ _ _ (fun U => J U / (q.a:ℂ)^3)‖ ≤ _
  rw [outgoing_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  refine (div_le_div_of_nonneg_right h₀ (pow_pos q.pos 3).le).trans_eq ?_
  have u := q.pos
  rw [beta,mul_one,show j+4+1=j+1+4 by omega,pow_add _ (j+1)]
  field_simp
  norm_num

lemma center_max (k : ℤ) (L : Period) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ p : Label,
      ‖Torus.center (beta 1 q.a) k q.ref p‖ ≤ beta 1 q.a := by
  obtain ⟨B,_,v⟩ := signed_centers k (L:=fun _ => 1) (fun _ => zero_lt_one)
  filter_upwards [(ref_grid_limit L).eventually v,(large_beta (r:=id) (spacing L)).eventually
    (eventually_ge_atTop B)] with q y b p
  exact (y p 0).trans b

end YMCS.Marked.Shell.LocalPhase
end
