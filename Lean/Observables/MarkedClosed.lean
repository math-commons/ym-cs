import MarkedStripPanel

/-!
# Closedness of simultaneous mode bounds under signed limits
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Dominance
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

open Freeze
open Five.Exterior.Counts (RangeCost stretch distanceRate excessAt toll slope diag)
variable {M E : ℝ} {t₂ : ℕ}

open Five.Exterior.Counts (excess_line excess_rotate stretch_pos toll_nn toll_succ toll_zero)
variable {J₀ : ℕ}

open Five.Exterior.Counts (discarded split_heat retained_range size_hi)

open Clover (mirrorSite pointwise)

variable {j₀ s₀ s₁ t₀' : ℕ}

variable {c₂ : Fin k₀ → ℝ}

variable {V₀ : Ultrafilter ι} {p₁ p₂ : ι → ℕ → ℝ} {u₁ u₂ : ℕ → ℝ}
variable {v₀ : ι → Fin k₀ → ℝ}

lemma extract_weights (V₀ : Ultrafilter ι) (k₀ : ℕ) (e : ι → Fin k₀ → ℝ)
    (h : ∀ᶠ i in (↑V₀:Filter ι), ∀ j, e i j ∈ Set.Icc (0:ℝ) B) :
    ∃ v : Fin k₀ → ℝ, (∀ j, v j ∈ Set.Icc (0:ℝ) B) ∧
      ∀ j, Tendsto (fun i => e i j) (↑V₀) (𝓝 (v j)) := by
  have w (j : Fin k₀) : ∃ z, z ∈ Set.Icc (0:ℝ) B ∧
      Tendsto (fun i => e i j) (↑V₀) (𝓝 z) :=
    isCompact_Icc.ultrafilter_le_nhds (V₀.map fun i => e i j)
      (le_principal_iff.mpr (h.mono fun _ a => a j))
  choose v x y using w
  exact ⟨v,x,y⟩

lemma closed_table (g : ∀ i, Approximates k₀ (p₁ i) (p₂ i) (v₀ i))
    (x : ∀ j, Tendsto (fun i => p₁ i j) (↑V₀) (𝓝 (u₁ j)))
    (y : ∀ j, Tendsto (fun i => p₂ i j) (↑V₀) (𝓝 (u₂ j))) :
    ∃ v, Approximates k₀ u₁ u₂ v := by
  obtain ⟨v,b,w⟩ := extract_weights V₀ k₀ v₀
    (((y 0).eventually_lt_const (lt_add_one (u₂ 0))).mono fun i e j =>
      ⟨((g i).1 j).1,((g i).1 j).2.trans e.le⟩)
  refine ⟨v,fun j => ⟨(b j).1,le_of_tendsto_of_tendsto (w j) (y 0)
    (.of_forall fun i => ((g i).1 j).2)⟩,?_⟩
  intro t
  have r : Tendsto (fun i => sampleSum (v₀ i) (p₁ i) t) (↑V₀) (𝓝 (sampleSum v u₁ t)) :=
    tendsto_finsetSum univ fun j _ => (w j).mul ((x j).pow t)
  have z := (y t).sub r
  exact ⟨ge_of_tendsto z (.of_forall fun i => ((g i).2 t).1),
    le_of_tendsto_of_tendsto z ((y 0).mul ((x k₀).pow t))
      (.of_forall fun i => ((g i).2 t).2)⟩

lemma close_series (g : ∀ i, ∃ v, Approximates k₀ (p₁ i) (p₂ i) v)
    (x : ∀ j, Tendsto (fun i => p₁ i j) (↑V₀) (𝓝 (u₁ j)))
    (y : ∀ j, Tendsto (fun i => p₂ i j) (↑V₀) (𝓝 (u₂ j))) :
    ∃ v, Approximates k₀ u₁ u₂ v := by
  choose v a using g
  exact closed_table a x y

#print axioms extract_weights
#print axioms closed_table
#print axioms close_series

end YMCS.Marked.Corner.Dominance
