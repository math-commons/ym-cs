import SheetRounding
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

variable {S : ℕ → ℝ} {N φ : ℕ → ℕ} {I : ℕ → Shape}

lemma stop_spacing (u : Tendsto S atTop atTop) :
    Tendsto (fun i => (S i)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨u.inv_tendsto_atTop,
    (u.eventually (eventually_gt_atTop 0)).mono fun _ e => inv_pos.mpr e⟩

lemma below_stop (l : ℕ+) (n : ℕ) (h : 0 < F) :
    (F*l.val^n)⁻¹ ≤ F⁻¹ := by
  have b : 1 ≤ (l.val:ℝ)^n := one_le_pow₀ (by exact_mod_cast l.pos)
  exact (inv_le_inv₀ (by positivity) h).mpr (le_mul_of_one_le_right h.le b)

lemma bare_spacing (d : ∀ i, 0 < S i) (u : Tendsto S atTop atTop)
    (e : ∀ i, a (φ i) = (S i*l.val^(N i))⁻¹) :
    Tendsto (fun i => a (φ i)) atTop (𝓝 0) := by
  simp_rw [e]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u.inv_tendsto_atTop
    (fun i => by have := d i; positivity) (fun i => below_stop _ _ (d i))

end
end YMCS.Torus.ObservationGrid
