import TorusStressReference
/-! Actual cutoff gaps converge for every supported index, independently of the common reference price. -/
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

def spacing (k : ℤ) (i : ℕ) (q : Mesh 1) := jump (direct k q) i / q.a

lemma unchanged (k : ℤ) (q : Mesh 1) (i : ℕ)
    (a : 0 < singleList k q i) (b : 0 < singleList k q 0) :
    levelAt k i q - levelAt k 0 q = spacing k i q := by
  rw [levelAt,levelAt,spacing,← sub_div,jump,Torus.ShortTrace.energy,Torus.ShortTrace.energy,
    Torus.ShortTrace.energy,Torus.ShortTrace.energy,list_identity,list_identity,
    log_mul (exp_pos _).ne' ((unharmed k q i).mp a).ne',
    log_mul (exp_pos _).ne' ((unharmed k q 0).mp b).ne']
  ring

theorem spacing_limit (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < t) (r : 0 < x) (s : 0 < y) (i : ℕ) (m : 0 < S.L x y i) :
    (∀ᶠ q in approach thermalNode (cell t x y), 0 < direct k q i ∧ 0 < direct k q 0) ∧
    Tendsto (spacing k i) (approach thermalNode (cell t x y)) (𝓝 (jump (S.L x y) i)) := by
  obtain ⟨a,u⟩ := supported_level f S p r s i m
  obtain ⟨b,v⟩ := supported_level f S p r s 0 (S.heat x y r s).top
  constructor
  · filter_upwards [a,b] with q c d
    exact ⟨(unharmed k q _).mp c,(unharmed k q _).mp d⟩
  exact (u.sub v).congr' ((a.and b).mono fun q e => unchanged k q i e.1 e.2)

end YMCS.Marked.Stress
end
