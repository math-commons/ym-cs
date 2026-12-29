import LoopTimeTrialOrbit
/-!
# Finite differences of separated scalar correlation functions give the Rayleigh quotient
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer CommonTime

lemma scan_delta (A : Flow E) (x : E) (t : ℝ≥0) :
    ⟪delta A x,A.T t (delta A x)⟫_ℂ =
    ⟪x,A.T t x⟫_ℂ - ⟪x,A.T (t+1) x⟫_ℂ -
      (⟪x,A.T (t+1) x⟫_ℂ - ⟪x,A.T (t+1+1) x⟫_ℂ) := by
  rw [delta,inner_sub_left,A.symm,← A.law,add_comm 1 t]
  simp only [map_sub,inner_sub_right,← A.law]

namespace Model
variable [CompleteSpace E] (A : Model S E) (v : TestWord)

lemma separated_scan {t : ℝ≥0} (p : 0 < t) :
    ⟪A.physical_probe v,(reduced A.flow).T t (A.physical_probe v)⟫_ℂ = scan S v t := by
  rw [physical_probe,Function.comp_apply,reduced_echo _ _ p,probe,A.shift,A.basis.inner]
  rfl

lemma scan_bend {t : ℝ≥0} (p : 0 < t) :
    ⟪delta (reduced A.flow) (A.physical_probe v),
      (reduced A.flow).T t (delta (reduced A.flow) (A.physical_probe v))⟫_ℂ = scanBend S v t := by
  rw [scan_delta,A.separated_scan _ p,A.separated_scan _ (add_pos p zero_lt_one),
    A.separated_scan _ (add_pos (add_pos p zero_lt_one) zero_lt_one)]
  rfl

lemma scan_third {t : ℝ≥0} (p : 0 < t) :
    ⟪delta (reduced A.flow) (A.physical_probe v),
      (reduced A.flow).T t (imageTrial A.flow (A.probe v))⟫_ℂ =
    lowerByOne (scanBend S v) t := by
  let V := reduced A.flow
  let x := delta V (A.physical_probe v)
  change ⟪x,V.T t (x - V.T 1 x)⟫_ℂ = _
  rw [map_sub,inner_sub_right,← V.law]
  exact congrArg₂ (· - ·) (A.scan_bend v p) (A.scan_bend v (add_pos p zero_lt_one))

lemma trajectory_pair (n : ℕ) (s t : ℝ) (p : 0 < s.toNNReal) :
    ⟪trajectory A.flow (A.probe v) n s,trajectory A.flow (A.probe v) n t⟫_ℂ =
      scanBend S v ((n:ℝ≥0)+n+s.toNNReal+t.toNNReal) := by
  let V := reduced A.flow
  let x := delta V (A.physical_probe v)
  change ⟪V.T n (V.T s.toNNReal x),V.T n (V.T t.toNNReal x)⟫_ℂ = _
  rw [V.symm,V.symm,← V.law,← V.law,← V.law,
    show s.toNNReal + (n:ℝ≥0) + n + t.toNNReal = n+n+s.toNNReal+t.toNNReal by ac_rfl]
  exact A.scan_bend _ (by positivity)

lemma trajectory_energy (n : ℕ) (s : ℝ) (p : 0 < s.toNNReal) :
    ⟪trajectory A.flow (A.probe v) n s,
      (reduced A.flow).T n (imageTrial A.flow (A.probe v))⟫_ℂ =
      lowerByOne (scanBend S v) ((n:ℝ≥0)+n+s.toNNReal) := by
  rw [trajectory,(reduced A.flow).symm,(reduced A.flow).symm,
    ← (reduced A.flow).law,← (reduced A.flow).law,
    show s.toNNReal + (n:ℝ≥0) + n = n+n+s.toNNReal by ac_rfl]
  exact A.scan_third _ (by positivity)

theorem trial_size (n : ℕ) :
    trialSize S v n = ‖(reduced A.flow).T n (trial A.flow (A.probe v))‖^2 := by
  rw [trialSize,trial_self]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae on_slit] with z hz
  exact (A.trajectory_pair v n z.1 z.2 hz).symm

theorem trial_energy (n : ℕ) :
    trialEnergy S v n = (⟪(reduced A.flow).T n (trial A.flow (A.probe v)),
      (reduced A.flow).T n (imageTrial A.flow (A.probe v))⟫_ℂ).re := by
  rw [trialEnergy,trial_pair]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [on_slit] with s p
  exact (A.trajectory_energy v n s p).symm
end Model

#print axioms scan_delta
#print axioms Model.separated_scan
#print axioms Model.scan_bend
#print axioms Model.scan_third
#print axioms Model.trajectory_pair
#print axioms Model.trajectory_energy
#print axioms Model.trial_size
#print axioms Model.trial_energy

end YMCS.Torus.WilsonLoop.Time
