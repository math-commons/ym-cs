import ProbeLetters
/-!
# Iterated differences and powers on a noncommutative group
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Probe
variable {X : Type*} [Group X] {H : X → Prop} {A B : Set (X → ℝ)}
  {b d : ℝ} {i j n : ℕ}

theorem Stable.walk (ha : Stable H A b) (L : List X) (hL : ∀ g ∈ L, H g)
    (T : (X → ℝ) →ₗ[ℝ] ℝ) (hK : 0 ≤ K) (h : ∀ f ∈ A, |T f| ≤ K) :
    ∀ f ∈ A, |T (delta L f)| ≤ b^L.length*K := by
  induction L generalizing T K with
  | nil => simpa [delta] using h
  | cons g L ih =>
    intro f hf
    have e : ∀ u ∈ A, |jumped T g u| ≤ b*K :=
      ha.rule _ (hL g List.mem_cons_self) _ _ hK h
    rw [List.length_cons, pow_succ, mul_assoc]
    exact ih (fun z hz => hL _ (List.mem_cons_of_mem _ hz)) _ (mul_nonneg ha.pos hK) e _ hf

def towers (A : Set (X → ℝ)) : ℕ → Set (X → ℝ)
  | 0 => {1}
  | m+1 => products (towers A m) A

theorem Stable.towers (ha : Stable H A b) (m : ℕ) :
    Stable H (Probe.towers A m) (m*b) := by
  induction m with
  | zero =>
    rw [Probe.towers, Nat.cast_zero, zero_mul]
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · rintro _ rfl x
      exact (abs_one (α:=ℝ)).le
    · rintro _ rfl g
      exact Set.mem_singleton _
    · rintro g _ T K _ _ _ rfl
      have e : jump g (1 : X → ℝ) = 0 := by ext x; simp [jump]
      simp [e]
  | succ m ih =>
    rw [Probe.towers, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

omit [Group X] in
lemma in_towers {f : X → ℝ} (hf : f ∈ A) (n : ℕ) :
    (fun x => f x^n) ∈ towers A n := by
  induction n with
  | zero => simp [towers, funext_iff]
  | succ n ih =>
    refine ⟨_,ih,f,hf,?_⟩
    ext x
    simp only [pow_succ, Pi.mul_apply]

theorem Stable.power (ha : Stable H A b) (L : List X) (hL : ∀ g ∈ L, H g)
    {f : X → ℝ} (hf : f ∈ A) (n : ℕ) (x : X) :
    |delta L (fun y => f y^n) x| ≤ (n*b)^L.length := by
  have p := ha.towers n
  simpa using p.walk L hL (LinearMap.proj x) zero_le_one
    (fun u hu => p.unit _ hu x) _ (in_towers hf _)

#print axioms Stable.power

end Probe

end YMCS.Level.PureGuard
