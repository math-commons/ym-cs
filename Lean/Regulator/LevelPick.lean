import LevelFrame
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

variable {W : ℕ → ℕ → ℝ} {φ : ℕ → ℕ}

lemma selection (a : ∀ i, Frame f i (W i)) :
    ∃ X : ℕ → ℝ, (∀ j, 0 ≤ X j) ∧ Antitone X ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
       ∀ j, Tendsto (fun i => W (φ i) j) atTop (𝓝 (X j)) := by
  let Y (i j : ℕ) : Set.Icc (0:ℝ) 1 := ⟨W i j,(a i).1 j,(a i).2.1 j⟩
  obtain ⟨z,φ,m,h⟩ := CompactSpace.tendsto_subseq Y
  have e (j : ℕ) : Tendsto (fun i => W (φ i) j) atTop (𝓝 (z j).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp h j)
  refine ⟨fun j => (z j).val,fun j => (z j).property.1,?_,φ,m,e⟩
  intro i j d
  exact le_of_tendsto_of_tendsto (e j) (e i)
    (Eventually.of_forall fun l => (a (φ l)).2.2.1 d)

end
end YMCS.Torus.ShortTrace
