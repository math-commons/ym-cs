import SignedFiveFiniteShifts
/-! Integrated cancellations can be tested on finite sums of accepted covariances alone. -/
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

variable {R R₁ : Selection}

lemma small_replacement (t₀ : Tendsto Q G₁ (approach thermalNode L)) (y : 0 < j)
    (a : ∃ K : ℝ, ∀ᶠ i in G₁, ‖T i-U i‖ ≤ K / scaleCount (Q i)^j) :
    Tendsto (fun i => T i-U i) G₁ (𝓝 0) := by
  obtain ⟨K,e⟩ := a
  exact squeeze_zero_norm' e
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop y.ne').comp ((ref_infty L).comp t₀)))

def FiniteTests (P : Mesh 1 → Prop) (o : ℕ+) (φ : ℝ) (k : ℤ) (R R₁ : Selection) (j : ℕ) :=
  (∀ L ∈ sizes, Tendsto (finiteDiag k R R₁ j) (netFilter P (aligned o φ L) id) (𝓝 0)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, Tendsto (finiteWord k R j p)
    (netFilter P (strideNode (blockPower o.val φ) univ X) Observation.grid) (𝓝 0))

theorem finite_tests (a : Reliable k R) (v₁ : Reliable k R₁) (y : 0 < j) :
    ThermalTests P o φ k ↔ FiniteTests P o φ k R R₁ j := by
  unfold ThermalTests FiniteTests
  apply and_congr
  · refine forall_congr' fun L => forall_congr' fun e => ?_
    have t : aligned o φ L ≤ approach (thermalNode (R:=1)) L := inf_le_left
    exact agree_limit ((small_replacement (L:=L) (Q:=id) (T:=diagShift k)
      (U:=finiteDiag k R R₁ j) tendsto_id y (a.finite_diag v₁ e j)).mono_left
        ((net_le P _ id).trans t))
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun X => forall_congr' fun e => ?_
  exact agree_limit ((small_replacement (T:=wordShift k p) (U:=finiteWord k R j p)
    (grid_tends X) y (a.finite_word e.1 p j)).mono_left
    ((net_le P _ Observation.grid).trans (stride_le (blockPower o.val φ) univ X)))

end YMCS.Marked.Shell.LocalPhase
end
