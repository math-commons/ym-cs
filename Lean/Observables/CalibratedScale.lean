import CalibratedTrace

/-!
# The top of a calibrated finite transfer list tends to the scaled ground weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

lemma top_scaled (V : Spectrum (Stress.rect P)) (i : 0 < L) (j : 0 < x)
    (U : Spectrum (box P L)) : log (U.L x x 0) = L * log (V.L (x*L) (x*L) 0) := by
  have p := mul_pos j i
  have b := (time_limit V p).comp (tendsto_id.atTop_mul_const i)
  have e : topDensity U x = topDensity V (x*L)*L^3 := by
    refine tendsto_nhds_unique (time_limit U j) ((b.mul_const (L^3)).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t q
    simp only [Function.comp_apply,id_eq,LimitRank.dens,box,Stress.rect]
    field_simp
  unfold topDensity at e
  field_simp at e
  linarith only [e]

theorem panel_top (a : Profile α₀ w₀ g k P)
    (p : ∀ i, 0 < α₀ i) (e : Tendsto α₀ atTop (𝓝[>] 0)) (i : 0 < L) (j : 0 < x)
    (V : Spectrum (Stress.rect P)) (u : Trace (box P L))
    (T : Tower α₀ w₀ g k L x x) :
    Tendsto (fun n => T.list n 0) atTop (𝓝 (exp (L*log (V.L (x*L) (x*L) 0)))) := by
  obtain ⟨U⟩ := spectra u
  have h := tendsto_pi_nhds.mp (T.ordered a p e i j j U) 0
  rwa [← top_scaled V i j U,exp_log (U.heat x x j j).top]

theorem unit_top (a : Profile α₀ w₀ g k P)
    (p : ∀ i, 0 < α₀ i) (e : Tendsto α₀ atTop (𝓝[>] 0)) (i : 0 < L)
    (V : Spectrum (Stress.rect P)) (u : Trace (box P L))
    (T : Tower α₀ w₀ g k L 1 1) :
    Tendsto (fun n => T.list n 0) atTop (𝓝 (exp (L*log (V.L L L 0)))) := by
  simpa only [one_mul] using panel_top a p e i one_pos V u T

#print axioms top_scaled
#print axioms panel_top
#print axioms unit_top

end YMCS.Five.Exterior.Slab.AlongTime
