import CloverShellSmoothStack
/-! Pass the high difference through the polynomial limit after factoring the marked stack. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

set_option maxHeartbeats 600000 in
theorem charged_high (p : 0 ≤ β) (l a b d : ℕ) (t : 0 < i) (z : block r 2 f)
    (e : r+1+(2*i+2*i*h) ≤ s) (c : Charged β l a b i B r f n u) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (weightedRead β l a b (2*i) f) h s‖ ≤
      Real.exp (n*B-u/32)*(d:ℝ)^h := by
  have v₀ := variation_limit (a:=fun j => scaledRaw β l j a b (2*i) f) d h s
    (scaled_limit p l a b (2*i) f)
  refine le_of_tendsto (v₀.norm.const_mul _) ?_
  unfold Charged at c
  filter_upwards [c] with j y
  obtain ⟨H,V,q₀,u₀,v⟩ := joint_exists p l j a b
  let W := Chart.signedSum β l j
  have g (n : ℕ) : 0 < W (dim n a b) := signed_pos p _ _ _
  let ρ := normalizer (2*i) (W (dim (2*i) a b))
  have q : (H.T^(2*i)).trace.re = ρ^(2*i) := by
    rw [u₀ _ (by omega),Complex.ofReal_re,normalizer_pow (by omega) (g _)]
  have cost : ‖V r f‖ / ρ^(r+1) ≤ Real.exp (n*B-u/32) :=
    (div_le_iff₀ (pow_pos (normalizer_pos _ _) _)).mpr (y H V ⟨q₀,u₀,v⟩)
  let m := s-(r+1)
  have k : 2*i+2*i*h ≤ m := by unfold m; omega
  have a₀ : s = m+(r+1) := by unfold m; omega
  rw [a₀,variation_offset]
  have id₀ := flux_scale (frame H.positive) (normalizer_pos _ _) (by omega) q k (V r f) d (r+1)
  refine le_trans (le_of_eq ?_) (id₀.trans (mul_le_mul_of_nonneg_right cost (by positivity)))
  refine congrArg (fun x : ℂ => ((2*i:ℕ):ℝ)^h * ‖x‖) (variation_local d h m ?_)
  intro n h₀
  have y₀ := (v r f z).1 (n+(r+1)) (by omega)
  rw [Nat.add_sub_cancel] at y₀
  rw [scaledRaw,y₀]
end Unpaired

end YMCS.Marked.Shell
end
