import SignedFiveThermalShift
/-! At a finite limit the scale factor tends to one. No bound on its product with an uncontrolled field is used. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

lemma anchor_value (a : Tendsto Q G₁ (approach thermalNode L)) (b₀ : Tendsto H G₁ G₂)
    (c₀ : Tendsto T G₂ (𝓝 z)) (n : ℕ) :
    Tendsto (fun i => moveFactor (Q i) n * T (H i)) G₁ (𝓝 z) := by
  have v := (move_one a n).mul (c₀.comp b₀)
  rw [one_mul] at v
  exact v

lemma shift_zero (a : Tendsto Q G₁ (approach thermalNode L)) (b₀ : Tendsto H G₁ G₁)
    (c₀ : Tendsto T G₁ (𝓝 z)) (e : ∀ i, T i = moveFactor (Q i) n * T (H i) + U i) :
    Tendsto U G₁ (𝓝 0) := by
  have v := c₀.sub (anchor_value a b₀ c₀ n)
  rw [sub_self] at v
  exact v.congr fun i => sub_eq_of_eq_add' (e i)

lemma shift_restore (a : Tendsto Q G₁ (approach thermalNode L)) (b₀ : Tendsto H G₁ G₂)
    (c₀ : Tendsto T G₂ (𝓝 z)) (y : Tendsto U G₁ (𝓝 0))
    (e : ∀ i, T i = moveFactor (Q i) n * T (H i) + U i) :
    Tendsto T G₁ (𝓝 z) := by
  have v := (anchor_value a b₀ c₀ n).add y
  rw [add_zero] at v
  exact v.congr fun i => (e i).symm

lemma diag_zero (h₀ : Tendsto (oneDiag k 0) (approach thermalNode L) (𝓝 z)) :
    Tendsto (diagShift k) (approach thermalNode L) (𝓝 0) :=
  shift_zero (Q:=id) tendsto_id (hub_limit L) h₀ (diag_shift k)

lemma words_zero {p : Fin n → Label}
    (h₀ : Tendsto (localRead k p) (approach fieldNode X) (𝓝 z)) :
    Tendsto (wordShift k p) (approach fieldNode X) (𝓝 0) :=
  shift_zero (grid_tends X) (hub_observation X) h₀ (word_shift k p)

end YMCS.Marked.Shell.LocalPhase
end
