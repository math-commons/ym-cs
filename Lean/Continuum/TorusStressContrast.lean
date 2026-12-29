import TorusStressGround
/-! Three neighboring times remove every affine contribution to the log trace, including multiplicity and pressure. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}

def contrast (f : ℝ → ℝ) (t : ℝ) :=
  exp (f t + f (t+2) - 2*f (t+1)) - 1

lemma contrast_affine (f : ℝ → ℝ) (a b t : ℝ) :
    contrast (fun s => f s + (a*s+b)) t = contrast f t := by
  unfold contrast
  ring_nf

lemma mass_log (h : HeatList f X) (t : ℝ) :
    heatMass f X t = exp (f t - t*log (X 0)) := by
  rw [heatMass,Real.rpow_def_of_pos h.top,mul_comm (log _),exp_sub]

lemma contrast_id (h : HeatList f X) (t : ℝ) :
    contrast f t * heatMass f X (t+1)^2 =
      heatMass f X t * heatMass f X (t+2) - heatMass f X (t+1)^2 := by
  rw [contrast,sub_mul,one_mul]
  congr 1
  simp only [mass_log h,sq,← exp_add]
  ring_nf

def bary (f : ℝ → ℝ) (X : ℕ → ℝ) (t : ℝ) := heatMass f X (t+1)/heatMass f X t

lemma mass_pos (h : HeatList f X) (p : 0 < t) : 0 < heatMass f X t :=
  zero_lt_one.trans_le (mass_ge h p)

end YMCS.Marked.Stress
end
