import SequenceProfile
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

def refPeriod (R : ℝ) : Period := fun _ => R

lemma Profile.read (p : Profile a w g k f) {P : Period} (h : P ∈ sizes)
    {U : SamplesAt R a → Shape}
    (t : Tendsto (fun x => (fun j => (realizes x).a*(U x j).val : Period))
      (along R a L) (𝓝 P)) :
    Tendsto (fun x => ShortTrace.normalized (beta g (realizes x).a) k
      (w (labels x)) (U x)) (along R a L) (𝓝 (f P)) := by
  have r : Tendsto (fun x : SamplesAt R a => (labels x,U x)) (along R a L)
      (boxes a P) := by
    apply tendsto_comap_iff.mpr
    refine ((shown R a L).fst_nhds.prodMk_nhds t).congr fun x => ?_
    change ((realizes x).a,_) = (a (labels x),fun j => a (labels x) * (U x j).val)
    rw [show a (labels x) = (realizes x).a from x.property.symm]
  refine ((p.2 P h).2.comp r).congr fun x => ?_
  change ShortTrace.normalized (beta g (a (labels x))) _ _ (U x) = _
  rw [show a (labels x) = (realizes x).a from x.property.symm]

def change (f : Period → ℝ) (R : ℝ) (L : Period) :=
  exp (f L - ((∏ i, L i)/R^3)*f (refPeriod R))

lemma change_at_self (f : Period → ℝ) (h : 0 < R) : change f R (refPeriod R) = 1 := by
  simp [change,refPeriod,Axis,h.ne']

end
end YMCS.Torus.ObservationGrid
