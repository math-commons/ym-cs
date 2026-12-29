import CloverShellAngles
/-! The full signed transport bound now uses only Wilson losses and relative plaquette losses. -/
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
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H I J' : Torus.Block}

def motion (p : Fin n → Label) (U V : Tiles n) :=
  ∑ i, rate (p i) (restrictOne i U) (restrictOne i V) * restWeight i U V

lemma motion_cont (p : Fin n → Label) :
    Continuous (fun s : Tiles n × Tiles n => motion p s.1 s.2) := by
  have r (i : Fin n) : Continuous (fun s : Tiles n × Tiles n =>
      rate (p i) (restrictOne i s.1) (restrictOne i s.2)) := by
    let T := fun s : Tiles n × Tiles n => (restrictOne i s.1,restrictOne i s.2)
    have t : Continuous T := ((restrict_cont i).comp continuous_fst).prodMk
      ((restrict_cont i).comp continuous_snd)
    simpa only [Function.comp_def,T] using (rate_cont (p i)).comp t
  refine continuous_finsetSum _ fun i _ => (r i).mul ?_
  refine continuous_finsetProd _ fun j _ => ?_
  by_cases v : j.val < i.val
  · simp only [if_pos v]
    exact (envelope_cont.comp (restrict_cont j)).comp continuous_snd
  simp only [if_neg v]
  exact (envelope_cont.comp (restrict_cont j)).comp continuous_fst

theorem angular_bound (p : Fin n → Label) (U V : Tiles n) :
    ‖tensor p U - tensor p V‖ ≤ motion p U V := by
  refine (travel_bound p U V).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => ?_))
  · rw [feature_eq,feature_eq]
    exact angle_change _ _ _
  split <;> exact envelope_nn _

lemma charge_action {K : Plan n} (b : Continuous K) (h : Continuous Q)
    {w : Tiles n × Tiles n → ℝ} (c : Continuous w) (d : ∀ U V, ‖Q U-Q V‖ ≤ w (U,V)) :
    action K Q ≤ ∫ s, ‖K s‖ * w s ∂(white n).prod (white n) := by
  have t : Continuous (fun s => ‖K s‖ * ‖Q s.1 - Q s.2‖) :=
    b.norm.mul ((h.comp continuous_fst).sub (h.comp continuous_snd)).norm
  exact integral_mono (t.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((b.norm.mul c).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun s => mul_le_mul_of_nonneg_left (d s.1 s.2) (norm_nonneg _))

theorem angular_first {K : Plan 1} (b : Continuous K) (p : Label) :
    action K (probe p) ≤ ∫ s, ‖K s‖ * rate p s.1 s.2 ∂(white 1).prod (white 1) :=
  charge_action b (probe_cont p) (rate_cont p) (angle_change p)

theorem angular_all {K : Plan n} (b : Continuous K) (p : Fin n → Label) :
    action K (tensor p) ≤ ∫ s, ‖K s‖ * motion p s.1 s.2 ∂(white n).prod (white n) :=
  charge_action b (tensor_cont p) (motion_cont p) (angular_bound p)

end YMCS.Marked.Shell
end
