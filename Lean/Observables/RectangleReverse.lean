import RectangleLate

/-!
# A growing entropy margin at every fixed pair of temperatures
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

theorem late (V : Spectrum (Stress.rect P)) (w : Stable (Stress.rect P) r) :
    ∃ μ > 0, ∀ x ≥ (1:ℝ), ∀ y ≥ (1:ℝ), ∀ a b : ℝ, 0 < a → a < b → b ≤ 1 →
      ∀ C : ℝ, ∀ᶠ R : ℝ in atTop,
        thermal (atTime (V.L (x*R) (y*R)) R) 1 r ≤ exp (-(μ*R)) ∧
        C < surplus (fun t => box P R t x y) a b (μ*R) := by
  obtain ⟨μ,p,h⟩ := gap V w
  obtain ⟨z,d,_,_,l⟩ := w
  refine ⟨μ,p,?_⟩
  intro x i y j a b k v e C
  have g := h (max x y) (i.trans (le_max_left ..))
  have t := entropy_limit l k v (zero_lt_one.trans_le i) (zero_lt_one.trans_le j)
  have s : 0 < 1-a := sub_pos.mpr (v.trans_le e)
  have f : Tendsto (fun R => μ*R) atTop atTop := tendsto_id.const_mul_atTop p
  have m := f.eventually (eventually_gt_atTop (C/(1-a)+(log d+1)))
  filter_upwards [g,m,t.eventually (gt_mem_nhds (lt_add_one _))] with R o q b₀
  refine ⟨o x ⟨i,le_max_left ..⟩ y ⟨j,le_max_right ..⟩,?_⟩
  rw [surplus,← div_lt_iff₀' s]
  linarith only [q,b₀]

lemma available (i : 0 < g₂) (j : Candidate g₂ k P) : Nonempty (Spectrum (Stress.rect P)) := by
  rw [show Stress.rect P = box P 1 by funext t x y; simp [box,Stress.rect]]
  exact spectra (unpriced i j one_pos)

theorem necessary (i : 0 < g₂) (j : Candidate g₂ k P) (w : Stable (Stress.rect P) r)
    (o : 1 < A) (u : A ≤ D) (C : ℝ) : Test P r A D C := by
  obtain ⟨V⟩ := available i j
  obtain ⟨μ,_,h⟩ := late V w
  obtain ⟨R,p,b,d⟩ := ((eventually_gt_atTop 0).and
    (h A o.le D (o.le.trans u) (1/2) 1 (by norm_num) (by norm_num) le_rfl C)).exists
  exact ⟨R,A,D,1/2,1,μ*R,_,p,⟨⟨le_rfl,u⟩,u,le_rfl⟩,by norm_num,by norm_num,le_rfl,
    line V p (zero_lt_one.trans o) (zero_lt_one.trans (o.trans_le u)),b,d.le⟩

#print axioms late
#print axioms available
#print axioms necessary

end YMCS.Five.Exterior.OneSquare.Rectangle
