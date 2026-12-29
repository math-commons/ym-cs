import SignedFiveRungFilters
/-! One canonical sequence for each continuum datum. Only the comparison uses arbitrary moving data. -/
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

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

def DyadicTests (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (k : ℤ) (R R₁ : Selection) :=
  (∀ L ∈ sizes, DyadicCheck (anchorFilter P o θ L) id (rungGrid o θ L) (chosenFirst k R R₁)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    DyadicCheck (markFilter P o θ X) Observation.grid (rungObs o θ X) (chosenWord k R p))

def SummableTests (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (k : ℤ) (R R₁ : Selection) :=
  (∀ L ∈ sizes, DyadicRate (anchorFilter P o θ L) id (rungGrid o θ L) (chosenFirst k R R₁)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    DyadicRate (markFilter P o θ X) Observation.grid (rungObs o θ X) (chosenWord k R p))

lemma complex_real_limit {F₀ : ι → ℝ} :
    (∃ y : ℝ, Tendsto (fun i => (F₀ i:ℂ)) G₁ (𝓝 (y:ℂ))) ↔ ∃ y, Tendsto F₀ G₁ (𝓝 y) := by
  constructor
  · rintro ⟨y,e⟩
    have g₀ := Complex.continuous_re.continuousAt.tendsto.comp e
    rw [Complex.ofReal_re] at g₀
    exact ⟨y,g₀⟩
  rintro ⟨y,e⟩
  exact ⟨y,e.ofReal⟩

theorem dyadic_tests (k : ℤ) (R R₁ : Selection) (y : ∀ q, ExactCount q → P q)
    (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) :
    (NetChosenFirst P o θ k R R₁ ∧ NetChosenWords P o θ k R) ↔ DyadicTests P o θ k R R₁ := by
  unfold NetChosenFirst NetChosenWords DyadicTests
  apply and_congr
  · refine forall_congr' fun L => forall_congr' fun l => ?_
    exact complex_real_limit.trans (dyadic_check _ (rung_anchor y m₀ a v l) (first_to_mesh _ _ _ _))
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun X => forall_congr' fun l => ?_
  exact dyadic_check _ (rung_sample (X:=X) y m₀ a v l.1) (word_to_mesh _ _ _ _)

theorem SummableTests.check (h₀ : SummableTests P o θ k R R₁)
    (y : ∀ q, ExactCount q → P q) (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) :
    DyadicTests P o θ k R R₁ := by
  constructor
  · intro L l
    exact (h₀.1 L l).check (rung_anchor y m₀ a v l) (first_to_mesh _ _ _ _) (rung_level _ _ _)
  intro n u p X l
  exact (h₀.2 n u p X l).check (rung_sample (X:=X) y m₀ a v l.1)
    (word_to_mesh _ _ _ _) (rung_level o θ X.1)

end YMCS.Marked.Shell.LocalPhase
end
