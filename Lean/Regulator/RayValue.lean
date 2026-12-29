import RayCore
import RaySize
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

def OneBlock (l : ℕ+) (k : ℤ) :=
  ∀ {R g : ℝ}, 0 < R → 0 < g → ∀ L ∈ sizes, ∀ s,
    ∃ z : ℝ, 0 < z ∧ Tendsto (partition g k)
      (path R (log l.val) L s) (𝓝 (z:ℂ))

open ShortTrace (moving adjusted Settles)
theorem renormalize (g : ℝ) (k : ℤ) (r : Mesh R) (c : ℝ) :
    ShortTrace.normalized (beta g r.a) k c r.sides -
      volumeRatio r * ShortTrace.normalized (beta g r.a) k c (cube r.ref) =
      physicalLog g k r - volumeRatio r * referenceLog g k r := by
  rw [ShortTrace.normalized,ShortTrace.normalized,physicalLog,referenceLog,ratio]
  have := Vacuum.Forest.count_pos (cube r.ref)
  field_simp
  ring

lemma original (v : 0 < g) (l : ℕ+) (s : ℝ) :
    initial l (coarse l s g) (depth (log l.val) s) =
      fun r : Mesh R => beta g r.a :=
  funext (fun r => coarse_value l s g r v)

lemma at_reference (hR : 0 < R) (hg : 0 < g) (k : ℤ)
    {c : Mesh R → ℝ} (L : Period) (s b : ℝ)
    (x : Settles (path R b L s)
      (moving (adjusted (fun r : Mesh R => beta g r.a) k c) Mesh.sides))
    (y : Settles (path R b L s)
      (moving (adjusted (fun r : Mesh R => beta g r.a) k c) (fun r => cube r.ref))) :
    ∃ z : ℝ, 0 < z ∧ Tendsto (partition g k) (path R b L s) (𝓝 (z:ℂ)) := by
  obtain ⟨X,a⟩ := x
  obtain ⟨Y,d⟩ := y
  have q := (relative_volume hR L).mono_left (finer _ b 0 _ s)
  have t := a.sub (q.mul d)
  refine ⟨_,exp_pos _,(Complex.continuous_ofReal.continuousAt.tendsto.comp t.rexp).congr ?_⟩
  intro r
  change (↑(exp (_ - _)) : ℂ) = _
  dsimp only [moving,adjusted]
  rw [renormalize,subtract_log (positive_trace k) hg]

end
end YMCS.Torus.ObservationGrid
