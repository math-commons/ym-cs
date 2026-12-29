import CloverShellMask
/-! A simultaneous bound on every signed separated product with moving mark positions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}

def joint (δ : ℝ) (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  lossCost (⋃ i, rooms δ o i) (mask (3*δ) o.node) (beta 1 o.grid.a) k
    (bundle (probes k p o)) (blurred (rooms δ o) (probes k p o) (beta 1 o.grid.a))

theorem signed_control (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ)
    (k : ℤ) (p : Fin n → Label) :
    ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ‖localRead k p o - exteriorRead δ k p o‖^2 ≤ joint δ k p o := by
  filter_upwards [moving_islands h b v,(grid_tends X).eventually (fine_eventually h.1 b)]
    with o w d
  have s (i : Fin n) : Detached (stencilZone (o.node i))ᶜ (probes k p o i) :=
    stencil_Q _ _ _ _ _
  exact common_cost (beta_pos o.grid).le k (w k p) (mask_raw _ _ s)
    (mask_outer _ ((width_le d).trans (by linarith : δ ≤ 3*δ)) s _)

theorem joint_transfer (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ)
    (k : ℤ) (p : Fin n → Label) {z : ℂ}
    (q : Tendsto (joint δ k p) (approach fieldNode X) (𝓝 0))
    (w : Tendsto (exteriorRead δ k p) (approach fieldNode X) (𝓝 z)) :
    Tendsto (localRead k p) (approach fieldNode X) (𝓝 z) := by
  have y := q.sqrt
  rw [Real.sqrt_zero] at y
  have t : Tendsto (fun o => localRead k p o - exteriorRead δ k p o)
      (approach fieldNode X) (𝓝 0) :=
    squeeze_zero_norm' ((signed_control h b v k p).mono fun _ e => Real.le_sqrt_of_sq_le e) y
  have u := t.add w
  simpa only [sub_add_cancel,zero_add] using u

end YMCS.Marked.Shell
end
