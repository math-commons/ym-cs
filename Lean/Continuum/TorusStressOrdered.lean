import TorusStressLimitBand
import LevelTail
/-! The heat sums are limits of moments of finite positive lists. A uniform first moment bounds the ordered entries. -/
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

variable {Z W : ℕ → ℕ → ℝ} {φ : ℕ → ℕ}

lemma padded_linear {z : ℕ → ℝ} (a : Padded z X) : HasSum X (z 1) := by
  simpa only [pow_one] using a.2.2 1 one_pos

lemma padded_ceiling {z : ℕ → ℝ} (a : Padded z X) (j : ℕ) : X j ≤ z 1 :=
  (padded_linear a).summable.le_tsum j (fun _ _ => a.1 _) |>.trans_eq
    (padded_linear a).tsum_eq

lemma ordered_select (a : ∀ n, Padded (Z n) (W n)) {B : ℝ} (u : ∀ n, Z n 1 ≤ B) :
    ∃ X : ℕ → ℝ, (∀ j, 0 ≤ X j) ∧ Antitone X ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, Tendsto (fun n => W (φ n) j) atTop (𝓝 (X j)) := by
  let Y (n j : ℕ) : Set.Icc (0:ℝ) B :=
    ⟨W n j,(a n).1 j,(padded_ceiling (a n) j).trans (u n)⟩
  obtain ⟨x,φ,m,p⟩ := CompactSpace.tendsto_subseq Y
  have h (j : ℕ) : Tendsto (fun n => W (φ n) j) atTop (𝓝 (x j).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp p j)
  refine ⟨fun j => (x j).val,fun j => (x j).property.1,?_,φ,m,h⟩
  intro i j b
  exact le_of_tendsto_of_tendsto (h j) (h i) (.of_forall fun n => (a (φ n)).2.1 b)

end YMCS.Marked.Stress
end
