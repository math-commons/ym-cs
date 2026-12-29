import SignedFivePhysical
/-! Every required physical product, including moving placements and exact re-centering. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {l c : ℝ}

theorem words_rate (k : ℤ) (h : L ∈ sizes) (w : 0 < n) (p : 0 < l) (d : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ o : Observation 1 n, o.grid = q → ∀ (P : Fin n → Label) (v : ℝ),
        c * MarkFlow.radius (beta 1 q.a/l) ≤ v →
          ‖gatedWord k P v o - localRead k P o‖ ≤ D*q.a^(j+1) := by
  obtain ⟨C,b,r⟩ := joint_window k h w p d
  have e : 0 < C := zero_lt_one.trans_le b
  refine ⟨wordFactor n C,by unfold wordFactor; positivity,fun j => ?_⟩
  filter_upwards [r (j+4*n),wide_eventually h,(spacing L).eventually
    (gt_mem_nhds zero_lt_one)] with q y z a o m P v t
  subst q
  exact (y o.node v t).word b a.le z P

def restrictedWord (k : ℤ) (p : Fin n → Label) (l c : ℝ) (o : Observation 1 n) :=
  gatedWord k p (c * MarkFlow.radius (beta 1 o.grid.a/l)) o

theorem words_limit (k : ℤ) {X : Samples n} (h : X.1 ∈ sizes)
    (w : 0 < n) (p : 0 < l) (d : 0 < c) (P : Fin n → Label) :
    Tendsto (fun o => restrictedWord k P l c o - localRead k P o)
      (approach fieldNode X) (𝓝 0) := by
  obtain ⟨D,_,a⟩ := words_rate k h w p d
  have t := ((spacing _).comp (grid_tends X)).const_mul D
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [(grid_tends X).eventually (a 0)] with o g
  simpa only [Function.comp_apply,restrictedWord,zero_add,pow_one] using g o rfl P _ le_rfl

end YMCS.Marked.Shell.LocalPhase
end
