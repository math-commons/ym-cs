import CloverShellAcceptedFlat
/-! Extract the signed part of a marked density beyond the weighted scalar magnitude. This leaves the whole marked value at every zero of the scalar. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}

def beyond (K : ℝ) (z t : ℂ) := (max (‖t‖ - K*‖z‖) 0 / ‖t‖) • t

lemma beyond_size (u : 0 ≤ K) (z t : ℂ) :
    ‖beyond K z t‖ = max (‖t‖ - K*‖z‖) 0 := by
  have g := mul_nonneg u (norm_nonneg z)
  by_cases h : t = 0
  · simp [h,beyond,max_eq_right (neg_nonpos.mpr g)]
  rw [beyond,norm_smul,Real.norm_of_nonneg (div_nonneg (le_max_right _ _) (norm_nonneg _)),div_mul_cancel₀ _
    (norm_ne_zero_iff.mpr h)]

lemma beyond_gap (u : 0 ≤ K) (z t : ℂ) :
    ‖t - beyond K z t‖ ≤ K * ‖z‖ := by
  have g := mul_nonneg u (norm_nonneg z)
  by_cases h : t = 0
  · simpa [h,beyond] using g
  have b := norm_pos_iff.mpr h
  have a := max_le (sub_le_self ‖t‖ g) b.le
  have y (r : ℝ) : t - r • t = (1-r) • t := by rw [sub_smul,one_smul]
  rw [beyond,y,norm_smul,Real.norm_of_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ b).mpr (by rwa [one_mul]))),sub_mul,one_mul,
    div_mul_cancel₀ _ b.ne']
  linarith only [le_max_left (‖t‖ - K*‖z‖) 0]



end MarkFlow

end YMCS.Marked.Shell
end
