import TorusStressDirectMass
import TorusStressFreeTime
/-! At fixed physical time the entire ground-normalized trace converges to its continuum counterpart. -/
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

def initialMass (k : ℤ) (q : Mesh 1) := rawMass k q (q.sides 2).val

lemma panel_mass (k : ℤ) (q : Mesh 1) :
    initialMass k q = exp (panel q k (q.sides 2).val (q.sides 0).val (q.sides 1).val) /
      thermalList k q 0 := by
  have v := normalize_sum (step_valid q k (q.sides 0).val (q.sides 1).val) (q.counts 2)
  refine Eq.trans ?_ v.tsum_eq
  apply tsum_congr
  intro i
  change relativePower k i q = (singleList k q i / singleList k q 0) ^ (q.sides 2).val
  rw [ratio_cancel,div_pow]
  rfl

lemma initial_limit (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < t) (r : 0 < x) (s : 0 < y) :
    Tendsto (initialMass k) (cutFilter x y t)
      (𝓝 (heatMass (slice P x y) (S.L x y) t)) := by
  obtain ⟨d,h⟩ := mesh_axes (cell t x y)
  have b := tendsto_pi_nhds.mp h
  have e := panel_limit (Q:=id) (M:=fun q => (q.sides 0).val) (J:=fun q => (q.sides 1).val)
    f d r s (b 0) (b 1) _ p (fun q => (q.sides 2).val) (b 2)
  have q := (transfer_limit f S p r s).entries 0
  exact (e.rexp.div q (rpow_pos_of_pos (S.heat _ _ r s).top t).ne').congr
    fun q => (panel_mass k q).symm

lemma reset_mass (k : ℤ) (q : Mesh 1) : initialMass k (resetTime q) = rawMass k q q.ref.val :=
  rfl

end YMCS.Marked.Stress
end
