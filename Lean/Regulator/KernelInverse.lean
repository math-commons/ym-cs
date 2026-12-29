import SpectralGap
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# A bounded analytic inverse from the free matrix and a small perturbation

Use the fixed adjoint of the unperturbed operator as preconditioner.
The perturbed operator can be complex and nonnormal.
-/

namespace YMCS.KernelInverse
open SpatialCost AbsoluteSeries KernelRows SpectralRows Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]

theorem applyLeft {L D V R : Matrix I I (A M)} (h : HasSum (fun n : ℕ => R^n) V)
    (eq : R = 1-L*D) : (V*L)*D = 1 ∧ D*(V*L) = 1 := by
  have t := h.summable.tsum_pow_mul_one_sub
  rw [h.tsum_eq,eq,sub_sub_cancel] at t
  rw [Matrix.mul_assoc]
  exact ⟨t,_root_.mul_eq_one_comm.mp (by rw [Matrix.mul_assoc]; exact t)⟩

omit [DecidableEq I] in
theorem negate {g : Geometry I M} {T : Matrix I I (A M)} {C : ℝ}
    (b : Rows g T C) : Rows g (-T) C := by
  simpa using scale b (-1)

theorem precondition (T : Matrix I I ℂ) (E : Matrix I I (A M)) :
    embed M (1-Tᴴ*T) + -(embed M Tᴴ * E) = 1-embed M Tᴴ * (embed M T+E) := by
  let f := (algebraMap ℂ (A M)).mapMatrix (m := I)
  change f (1-Tᴴ*T) + -(f Tᴴ * E) = 1-f Tᴴ * (f T+E)
  rw [map_sub,map_one,map_mul,Matrix.mul_add,sub_add_eq_sub_sub,sub_eq_add_neg (_-_) _]

variable {J Y : Type*} [Nonempty I] [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (s : J → Y) {r B δ q C H ε : ℝ} {k : ℕ}

theorem solve (hr : 0 ≤ r) (T : Matrix I I ℂ)
    (sm : δ ≤ 1) (nn : 0 ≤ δ) (op : ‖T‖ ≤ 1)
    (low : ∀ x : EuclideanSpace ℂ I, δ*‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (n := I) T x‖)
    (b : 0 ≤ B) (u : 0 ≤ q) (hH : 0 ≤ H)
    (l : B * (1-δ^2/2)^k ≤ q^(k+1))
    (hF : ∀ i, ∑ j, Real.exp ((k+1:ℝ)*(2*r) * dist (p i) (p j)) *
      ‖((1 : Matrix I I ℂ)-Tᴴ*T) i j‖ ≤ B)
    (adj : ∀ i, ∑ j, Real.exp (r * dist (p i) (p j)) * ‖Tᴴ i j‖ ≤ H)
    (c : 0 ≤ C) (shell : ∀ i, ∑ j, Real.exp (-r * dist (p i) (p j)) ≤ C)
    {E : Matrix I I (A (J →₀ ℕ))} (e : 0 ≤ ε)
    (small : Rows (actual p s hr) E ε) (lt : q+C*(H*ε) < 1) :
    ∃ V, V*(embed _ T+E) = 1 ∧ (embed _ T+E)*V = 1 ∧
      Rows (actual p s hr) V (C*(1-(q+C*(H*ε)))⁻¹*H) := by
  have h := initial p s hr Tᴴ adj
  obtain ⟨U,hu,bU⟩ := analytic p s hr _ b (SpectralGap.dirac T nn sm op low) u l hF c shell
    (mul_nonneg hH e) (negate (product h small e)) lt (fun _ => 1) (by simp)
  simp only [one_smul] at hu
  have inv := applyLeft hu (precondition T E)
  exact ⟨_,inv.1,inv.2,product bU h hH⟩

end
end YMCS.KernelInverse
