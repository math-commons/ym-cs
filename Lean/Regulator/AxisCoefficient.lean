import MeshAxis
import MatrixCoefficient

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

variable {r : Mode M}

theorem mesh_samples (x : Site M) (f : Mode M → ℂ) (G : Mode M → ℂ → ℂ)
    {s : ℝ} (e : ∀ n : ℕ, n * spacing M k ≤ s → ∀ q, G q ((n:ℂ)*spacing M k) =
      f (q + n • tick M k)) :
    equivariant s (spacing M k) (tick M k x) (fun z => rowCoef x fun q => G q z) := by
  intro n p
  have a : n * spacing M k ≤ s := by linarith [spacing_pos M k]
  have b : (n+1:ℕ) * spacing M k ≤ s := by simpa using p
  rw [show (n:ℂ)*spacing M k+spacing M k = ((n+1:ℕ):ℂ)*spacing M k by push_cast;ring]
  simp_rw [e _ b,e _ a]
  have r (q : Mode M) : q + (n+1) • tick M k = q + tick M k + n • tick M k := by
    rw [succ_nsmul]; abel
  simp_rw [r]
  exact row_shift x (fun q => f (q + n • tick M k)) _

theorem axis_coefficient (x : Site M) (f : Mode M → ℂ) (G : Mode M → ℂ → ℂ)
    {s B : ℝ} (p : 0 < s) (b : 0 ≤ B) (c : s ≤ 1)
    (w : ∀ q z, ‖z‖ ≤ s → DifferentiableAt ℂ (G q) z ∧ ‖G q z‖ ≤ B)
    (e : ∀ {a : Mode M} {z : ℂ}, Along a k z → ‖z‖ ≤ s → ∀ q, G q z = f (q+a)) :
    Real.exp (|((x k).valMinAbs:ℝ)| * s/(2*Real.pi)*Real.log 2) * ‖rowCoef x f‖ ≤ 2*B := by
  have t : equivariant s (spacing M k) (tick M k x) (fun z => rowCoef x fun q => G q z) := by
    apply mesh_samples x f
    intro n h q
    exact e (on_mesh M k n (h.trans c)) (by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (spacing_pos M k)]
      exact h) q
  rw [tick_at _ _ _ (x k).valMinAbs (ZMod.coe_valMinAbs _)] at t
  have y := decay p b (spacing_pos M k) (fun z h => row_diff x G fun q => (w q z h).1)
    (fun z h => row_norm x _ fun q => (w q z h).2) (short_tick M k x) t
  have u (q : Mode M) : G q 0 = f q := by
    simpa using e (along_zero M k) (by simp [p.le]) q
  simpa only [u] using y
end
end YMCS.Torus.Schur.Window
