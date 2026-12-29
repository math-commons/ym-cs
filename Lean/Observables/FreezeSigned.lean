import FreezeLimit

/-!
# Removal of the polynomial regulator on a common spectral sequence
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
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

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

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

def Represents (β : ℝ) (l a b r : ℕ) (L₀ : Fin m → Input → ℂ)
    (Y : ℕ → Cutoff.Panel) (W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J) :=
  (∀ i, Tendsto (fun j => unitWeight (Cutoff.raw (Y j)) i) atTop
    (𝓝 (unitWeight (bareList l β a b) i))) ∧
  ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop →
    ∀ {Z₁ : ℕ → Fin m → ℂ} {c₀}, Tendsto Z₁ atTop (𝓝 c₀) →
    ∀ n s, Tendsto (fun j => sequence Y W₁ r n s (ψ j) (Z₁ j)) atTop
      (𝓝 (scaled β l a b r n L₀ s c₀))

theorem represent (p : 0 ≤ β) (l a b : ℕ)
    (z : ∀ i, Local r 2 (L₀ i)) (u : ∀ i, Continuous (L₀ i)) :
    ∃ Y W₁, Represents β l a b r L₀ Y W₁ := by
  choose Y e W₁ v using fun j => common p l j a b z u
  obtain ⟨ψ,h,o⟩ := select p e
  refine ⟨Y ∘ ψ,fun j => W₁ (ψ j),fun i => ?_,?_⟩
  · exact (o i).div (o 0) (bare_valid _ _ _ p).top.ne'
  intro φ y Z₁ c₀ t n s
  exact sequence_limit (Y:=Y) (W₁:=W₁) p v u (h.tendsto_atTop.comp y)
    ((o 0).comp y) t n s

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

lemma Represents.limit (h : Represents β l a b r L₀ Y W₁) (n s : ℕ) (c₀ : Fin m → ℂ) :
    Tendsto (fun j => sequence Y W₁ r n s j c₀) atTop (𝓝 (scaled β l a b r n L₀ s c₀)) :=
  h.2 id tendsto_id tendsto_const_nhds n s

lemma Represents.anti (h : Represents β l a b r L₀ Y W₁) (n : ℕ) (c₀ : Fin m → ℂ)
    (q : s ≤ t) : scaled β l a b r n L₀ t c₀ ≤ scaled β l a b r n L₀ s c₀ := by
  refine le_of_tendsto_of_tendsto (h.limit n t c₀) (h.limit n s c₀) (.of_forall fun j => ?_)
  exact div_le_div_of_nonneg_right (path_anti _ _ _ q) (pow_nonneg (raw_nn ..) _)

lemma Represents.nn (h : Represents β l a b r L₀ Y W₁) (n s : ℕ) (c₀ : Fin m → ℂ) :
    0 ≤ scaled β l a b r n L₀ s c₀ := by
  refine ge_of_tendsto (h.limit n s c₀) (.of_forall fun j => ?_)
  exact div_nonneg (path_nn ..) (pow_nonneg (raw_nn ..) _)

#print axioms represent
#print axioms Represents.limit
#print axioms Represents.anti
#print axioms Represents.nn

end YMCS.Marked.Corner.Freeze
