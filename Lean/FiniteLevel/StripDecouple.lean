import StripMeshes
/-!
# Uniform decoupling for any bounded number of distinct time slices
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}

lemma narrow (m : ℕ) (a : 0 < x) (h : 0 < δ) (p : 0 ≤ C) :
    ∃ y : ℝ, 0 < y ∧ y < x ∧ (m:ℝ)*(y/2)*C < x*δ := by
  have e : 0 < (m:ℝ)*C+1 := by positivity
  let y := min (x/2) (x*δ/((m:ℝ)*C+1))
  have z : 0 < y := by unfold y; positivity
  refine ⟨y,z,(min_le_left _ _).trans_lt (half_lt_self a),?_⟩
  have g : y*((m:ℝ)*C+1) ≤ x*δ := (le_div_iff₀ e).mp (min_le_right _ _)
  linarith only [g,z,mul_pos a h]

theorem all_dates (q : Family lmt W b₀ L) (l m : ℕ) (a : 0 < δ) :
    ∀ᶠ i in lmt, Good (W i) (b₀ i) l m δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  obtain ⟨y,e,t,v⟩ := narrow m (q.live 2) a (show 0 ≤ cap D l by unfold cap; positivity)
  have g := approach (a₀:=fun i => (W i 0).val) (a₁:=fun i => (W i 1).val)
    (u:=fun i => depth (b₀ i) y) (v:=fun i => remainder (W i) (b₀ i) y)
    l m (shorter q e) (ambient q e t) (longer q e t) p a (by simpa [replace] using v)
  filter_upwards [g,legal_cut q e t] with i h u
  change Good (resize (W i) (depth (b₀ i) y) (remainder (W i) (b₀ i) y)) _ _ _ _ at h
  rwa [restores u] at h

theorem decouple (q : Family lmt W b₀ L) (l m : ℕ)
    (A : ∀ i, History (W i)) (b : ∀ᶠ i in lmt, (dates (A i)).card ≤ m) :
    Tendsto (fun i => expectation (b₀ i) l
      (fun U => Layer.eval (A i) U * Physical.source l (b₀ i) U)) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [all_dates q l m e,b] with i h y
  rw [dist_zero_right]
  exact h (A i) y

#print axioms narrow
#print axioms all_dates
#print axioms decouple

end YMCS.Marked.FiniteLevel.Flow.Strips
