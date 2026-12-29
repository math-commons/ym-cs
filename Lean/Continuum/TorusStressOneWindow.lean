import TorusStressNeighbor
import TorusStressPointSpan
/-! The scalar limit determines the Wilson secant on a selected interval. Use that secant to separate the two clover errors. -/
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

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}
variable {U H : Mesh 1 → ℝ}

def averageAt (f : ℝ → ℝ) (t : ℝ) :=
  (∫ s in (1:ℝ)..t, f s) / (t-1)

lemma chord_thru (f : ℝ → ℝ) (t : ℝ) :
    chord (thru f) t = averageAt f t := by simp [chord,thru,averageAt]

lemma mean_identity (q : Mesh 1) (k : ℤ) (p : 0 < t) :
    3 * (∏ i, lengths q i) * averageAt (mark q k) t + averageAt (contact q k) t =
      -2 * chord (balance q k) t := by
  rw [averageAt,averageAt,chord,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact congrArg (· / (t-1)) (thru_split q k p)

lemma mean_error (q : Mesh 1) (k : ℤ) (p : 0 < t) (j : t ≠ 1) :
    wedge (feedback q k) t = averageAt (mark q k) t - firstReal k q := by
  rw [wedge_eq (thru_mark k) (mark_primitive k) (fun r _ => feedback_cont r k) q p j,
    chord_thru,mark_unit]

def WindowData (k : ℤ) (L : Period) (U : Mesh 1 → ℝ) (z : ℝ) : Prop :=
  (∀ q, 0 < U q ∧ U q ≠ 1) ∧ Tendsto U (approach thermalNode L) (𝓝 1) ∧
    Tendsto (fun q => chord (balance q k) (U q)) (approach thermalNode L) (𝓝 z)

def WindowTest (k : ℤ) (L : Period) (U : Mesh 1 → ℝ) : Prop :=
  (∃ c, Tendsto (fun q => averageAt (contact q k) (U q)) (approach thermalNode L) (𝓝 c)) ∧
  Tendsto (fun q => wedge (feedback q k) (U q)) (approach thermalNode L) (𝓝 0)

end YMCS.Marked.Stress
end
