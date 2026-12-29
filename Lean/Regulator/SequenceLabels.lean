import SequenceNode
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

lemma reference_size (R : ℝ) (a : ℕ → ℝ) (L : Period) :
    Tendsto (fun x : SamplesAt R a => x.val.2.a*x.val.2.ref.val) (along R a L) (𝓝 R) := by
  have h : Tendsto (fun x : SamplesAt R a => x.val.2.a)
      (along R a L) (𝓝 0) := (shown R a L).fst_nhds
  have q := h.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun x : SamplesAt R a => R-x.val.2.a/2)
    (h := fun x : SamplesAt R a => R+x.val.2.a/2)
    (by simpa using q.const_sub R) (by simpa using q.const_add R)
    (fun x => ?_) (fun x => ?_)
  · exact sub_le_comm.mp (by linarith only [(abs_le.mp x.val.2.nearest).1])
  · linarith only [(abs_le.mp x.val.2.nearest).2]

end
end YMCS.Torus.ObservationGrid
