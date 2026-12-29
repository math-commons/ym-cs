import TorusStressTransfer
/-! Convergence of every supported energy in physical units, with eventual positivity of its discrete representative. -/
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

def singleList (k : ℤ) (q : Mesh 1) :=
  stepList q k (q.sides 0).val (q.sides 1).val

def levelAt (k : ℤ) (i : ℕ) (q : Mesh 1) :=
  Torus.ShortTrace.energy (singleList k q) i / q.a

lemma level_scale (k : ℤ) (i : ℕ) (q : Mesh 1) :
    Torus.ShortTrace.energy (thermalList k q) i / lengths q 2 = levelAt k i q := by
  have a := q.pos
  have v : 0 < ((q.sides 2).val:ℝ) := by exact_mod_cast (q.sides 2).property
  change -log (singleList k q i ^ (q.sides 2).val) / (q.a*(q.sides 2).val) =
    -log (singleList k q i)/q.a
  rw [log_pow]
  field_simp

theorem supported_level (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < t) (r : 0 < x) (s : 0 < y) (i : ℕ) (m : 0 < S.L x y i) :
    (∀ᶠ q in approach thermalNode (cell t x y), 0 < singleList k q i) ∧
    Tendsto (levelAt k i) (approach thermalNode (cell t x y))
      (𝓝 (Torus.ShortTrace.energy (S.L x y) i)) := by
  have w := (transfer_limit f S p r s).entries i
  have a : 0 < atTime (S.L x y) t i := rpow_pos_of_pos m _
  constructor
  · filter_upwards [w.eventually (lt_mem_nhds a)] with q g
    have z : 0 ≤ singleList k q i := (step_valid q k _ _).1 i
    change 0 < singleList k q i ^ (q.sides 2).val at g
    refine z.lt_of_ne fun d => ?_
    rw [← d,_root_.zero_pow (show (q.sides 2).val ≠ 0 from (q.sides 2).property.ne')] at g
    exact lt_irrefl _ g
  have d : Tendsto (fun q : Mesh 1 => lengths q 2) (approach thermalNode (cell t x y))
      (𝓝 t) := tendsto_pi_nhds.mp (mesh_axes (cell t x y)).2 2
  have v := (w.log a.ne').neg.div d p.ne'
  have g : -log (atTime (S.L x y) t i)/t = Torus.ShortTrace.energy (S.L x y) i := by
    rw [atTime,log_rpow m,Torus.ShortTrace.energy]
    field_simp
  rw [g] at v
  exact v.congr (level_scale k i)

end YMCS.Marked.Stress
end
