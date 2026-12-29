import TorusStressReturn
/-! The normalized one-state tail bounds a doubling deficit, independently of the ground energy. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

lemma log_mass (h : HeatList f X) (t : ℝ) :
    log (heatMass f X t) = f t - t*log (X 0) := by rw [mass_log h,log_exp]

lemma mass_drop (h : HeatList f X) (p : 0 < t) :
    2*f t - f (2*t) ≤ 2 * rest (unitWeight X) 1 t := by
  have a := (relative_list h).sides 1 p
  rw [← mass_log h] at a
  simp only [sum_range_one,unit_top h,one_rpow] at a
  have b := log_le_sub_one_of_pos (mass_pos h p)
  have c := log_nonneg (mass_ge h (show 0 < 2*t by positivity))
  rw [log_mass h] at b c
  linarith only [a,b,c]

lemma drop_box (h : Regular P) (p : 0 < t)
    (a : ∀ x ∈ Set.Icc t (2*t), ∀ y ∈ Set.Icc t (2*t),
      2*rect P t x y - rect P (2*t) x y ≤ u) :
    cubeCost (Five.box P t) ≤ 7*u := by
  have b : t ∈ Set.Icc t (2*t) := ⟨le_rfl,by linarith⟩
  have d : 2*t ∈ Set.Icc t (2*t) := ⟨by linarith,le_rfl⟩
  have r : 0 < 2*t := by positivity
  simp only [cubeCost,Five.box,one_mul]
  change 8*rect P t t t - rect P (2*t) (2*t) (2*t) ≤ 7*u
  linarith only [a _ b _ b,a _ b _ d,a _ d _ d,
    h.trace.turn p p r,h.trace.turn r p r,h.trace.turn r r p]

lemma tail_fades (p : 0 < μ) (C : ℝ) :
    Tendsto (fun B : ℝ => C * exp (-μ * (3*B))) atTop (𝓝 0) := by
  have r := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_id.const_mul_atTop (show (0:ℝ)<3 by norm_num)).const_mul_atTop p))).const_mul C
  rw [mul_zero] at r
  exact r.congr fun _ => by simp [neg_mul]

end YMCS.Marked.Stress
end
