import TorusStressOverlap
/-! Convergence in absolute sum, with summability and ordered entry convergence both exposed. -/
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

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A Z : ι → ℕ → ℝ} {F : ℕ → ℝ} {n : ℕ}

structure ListLimit (l : Filter ι) (A : ι → ℕ → ℝ) (X : ℕ → ℝ) : Prop where
  entries : ∀ j, Tendsto (fun i => A i j) l (𝓝 (X j))
  sum : ∀ᶠ i in l, Summable (fun j => |A i j-X j|)
  error : Tendsto (fun i => distanceList (A i) X) l (𝓝 0)

theorem Moves.total (w : Moves l A Z X F) : ListLimit l A X := by
  refine ⟨w.entry,w.data.mono fun _ a => (distance_total a w.target).summable,?_⟩
  have h := ((w.sums 1 one_pos).add_const (F 1)).sub (w.overlap.const_mul 2)
  rw [show F 1 + F 1 - 2 * F 1 = 0 by ring] at h
  exact h.congr' (w.data.mono fun _ a => (distance_total a w.target).tsum_eq.symm)

lemma integer_list (h : HeatList f X) :
    Padded (fun n => exp (f n)) X := by
  refine ⟨h.1,h.2.1,fun n p => ?_⟩
  simpa only [rpow_natCast] using h.2.2 n (by exact_mod_cast p)

lemma HeatFamily.moves {A' : ι → ℝ → ℝ} (w : HeatFamily l A' A f X) :
    Moves l A (fun i n => exp (A' i n)) X (fun n => exp (f n)) :=
  ⟨integer_list w.base,w.lists.mono fun _ d => integer_list d,
    fun n p => (w.limits _ (by exact_mod_cast p : (0:ℝ)<n)).rexp⟩

theorem shape_motion (h : Regular P) (S : Spectrum (rect P)) {z₀ : ℝ × ℝ} (p : z₀ ∈ spatial) :
    ListLimit (𝓝 z₀) (atShape S) (atShape S z₀) :=
  (family_at h S p).moves.total

end YMCS.Marked.Stress
end
