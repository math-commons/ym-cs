import CloverShellSmoothScale
/-! Heat normalization shared across arbitrary finitely many powers before removal of the regulator approximation. -/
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

def scaledRaw (β : ℝ) (l j a b w : ℕ) (f : Probe) (s : ℕ) :=
  rawZ β l j (dim s a b) f / (normalizer w (Chart.signedSum β l j (dim w a b)):ℂ)^s

set_option maxHeartbeats 600000 in
theorem raw_high (p : 0 ≤ β) (l j a b d : ℕ) (t : 0 < i) (z : block r 2 f)
    (e : r+1+(2*i+2*i*h) ≤ s) (y : 0 ≤ C)
    (c : entry β l j (dim (span r i) a b) (expand r 2 i f) *
      Real.exp (resizeLog (Chart.signedSum β l j) (2*i) (span r i) a b) ≤ C^(2*i)) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (scaledRaw β l j a b (2*i) f) h s‖ ≤ C*(d:ℝ)^h := by
  obtain ⟨H,V,_,u,v⟩ := joint_exists p l j a b
  haveI : Nonempty H.J := heat_nonempty H (by
    have g := u 1 one_pos
    rw [pow_one] at g
    rw [g,Complex.ofReal_re]
    exact signed_pos p _ _ _)
  let W := Chart.signedSum β l j
  have g (n : ℕ) : 0 < W (dim n a b) := signed_pos p _ _ _
  let ρ := normalizer (2*i) (W (dim (2*i) a b))
  have q : (H.T^(2*i)).trace.re = ρ^(2*i) := by
    rw [u _ (by omega),Complex.ofReal_re,normalizer_pow (by omega) (g _)]
  have cost : ‖V r f‖ / ρ^(r+1) ≤ C := by
    apply scale_norm _ t (g _) y
    rw [(v r f z).2 i t]
    rw [entry,span,scale_eq _ (signed_pos p l j) (by omega)] at c
    exact (div_le_div_of_nonneg_right (Complex.re_le_norm _) (pow_pos (g _) _).le).trans c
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
