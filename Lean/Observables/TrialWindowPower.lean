import TrialWindowCancel

/-!
# Three simultaneous limits at the common integer time count
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

lemma phase_limit (u : 0 < L) : Tendsto (phase L) atTop (𝓝 1) :=
  Strip.Cutoff.reading_limit (spacing_pos u) (spacing_limit u) u one_pos

lemma batch_limit (a : Profile (spacing L) w₀ g k P) (u : 0 < L)
    (T : Tower (spacing L) w₀ g k L 1 1) :
    Tendsto (batch T) atTop (𝓝 (exp (Stress.rect P L L L))) := by
  have p := spacing_pos u
  have b := panel_value a p (spacing_limit u) u one_pos one_pos one_pos
  rw [show box P L 1 1 1 = Stress.rect P L L L by simp [box,Stress.rect]] at b
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have d := tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [zero_add] at d
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ d
  filter_upwards [T.approx p u 1] with i e
  exact (dist_triangle _ _ _).trans (add_le_add_left e.le _)

lemma top_limit (a : Profile (spacing L) w₀ g k P) (u : 0 < L)
    (V : Spectrum (Stress.rect P)) (h : Trace (box P L))
    (T : Tower (spacing L) w₀ g k L 1 1) (U : Tower (spacing L) w₀ g k L 3 3) :
    Tendsto (principal T) atTop (𝓝 (exp (L*log (V.L L L 0)))) ∧
    Tendsto (principal U) atTop (𝓝 (exp (L*log (V.L (3*L) (3*L) 0)))) := by
  have p := spacing_pos u
  have t := spacing_limit u
  have b := phase_limit u
  have x := (unit_top a p t u V h T).rpow b (.inr one_pos)
  have y := (panel_top a p t u (by norm_num : (0:ℝ) < 3) V h U).rpow b (.inr one_pos)
  rw [rpow_one] at x y
  exact ⟨x,y⟩

#print axioms phase_limit
#print axioms batch_limit
#print axioms top_limit

end YMCS.Five.Exterior.Slab.AlongTime.Window
