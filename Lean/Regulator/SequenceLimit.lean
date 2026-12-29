import SequenceRef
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

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

variable {w : ℕ → ℝ} {f : Period → ℝ}

lemma Profile.convert (p : Profile a w g k f) (q : 0 < g) (hR : 0 < R) (h : L ∈ sizes) :
    Tendsto (fun x : SamplesAt R a => partition g k (realizes x))
      (along R a L) (𝓝 (change f R L : ℂ)) := by
  have x := p.read (R := R) (L := L) h (U := fun x => (realizes x).sides)
    (shown R a L).snd_nhds
  have y := p.read (R := R) (L := L) (P := refPeriod R) (fun _ => hR)
    (U := fun x => cube (realizes x).ref) (tendsto_pi_nhds.mpr fun _ => reference_size R a L)
  have e : Tendsto realizes (along R a L) (approach (thermalNode (R := R)) L) :=
    tendsto_comap_iff.mpr (shown R a L)
  have z := x.sub (((relative_volume hR L).comp e).mul y)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp z.rexp).congr (fun i => ?_)
  change (↑(exp (ShortTrace.normalized (beta g (realizes i).a) k (w (labels i))
    (realizes i).sides - volumeRatio (realizes i) * _)) : ℂ) = _
  rw [renormalize,subtract_log (positive_trace k) q]

def SelectedLimit (a : ℕ → ℝ) (g : ℝ) (k : ℤ) (f : Period → ℝ) :=
  ∀ R : ℝ, 0 < R →
    Returns (display (R := R) (a := a)) (fun x => partition g k (realizes x))
      sizes (fun L => (change f R L : ℂ)) ∧
        (∀ L ∈ sizes, 0 < change f R L) ∧ change f R (refPeriod R) = 1

end
end YMCS.Torus.ObservationGrid
