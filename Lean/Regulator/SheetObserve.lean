import SheetRoom
import SheetPath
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

def Recipe.observe (r : Recipe l τ k) (R t x y F : ℝ) (n : ℕ) :=
  r.readout R F (atStop t x y F) n

lemma Profile.observe (v : Profile a w 4 k f) (p : 0 < R) (h : ShortTriple R t x y)
    (b : 54*R^3 ≤ r.V) (d : ∀ i, 0 < S i) (u : Tendsto S atTop atTop)
    (e : ∀ i, a (φ i) = (S i*l.val^(N i))⁻¹) :
    Tendsto (fun i => r.observe R t x y (S i) (N i))
      atTop (𝓝 (defect f t x y)) := by
  obtain ⟨i,j,q⟩ := h.live p
  have c := v.cover i j q d u e
  obtain ⟨σ,z,m⟩ := r.accurate p
  have a : Tendsto (fun i => r.observe R t x y (S i) (N i) -
      actualBill l k (S i) (atStop t x y (S i)) (N i)) atTop (𝓝 0) := by
    have l := (sheet_error r.V r.charges.2.1 z).comp u
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [u.eventually m,u.eventually (eventually_ge_atTop R⁻¹)] with j g w
    obtain ⟨x₁,x₂⟩ := h.room p b w
    exact (g _ x₁ x₂ _).2.2
  simpa only [sub_add_cancel,zero_add] using a.add c

end
end YMCS.Torus.ObservationGrid
