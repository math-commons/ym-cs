import ShortCriterion
/-!
# Difference bounds closed under tensor products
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

def jump {R : Type*} [Sub R] (g : X) (f : X → R) (x : X) := f x - f (x*g)
def delta {R : Type*} [Sub R] : List X → (X → R) → X → R
  | [], f => f
  | g :: L, f => jump g (delta L f)

def leftProd (T : (X → ℝ) →ₗ[ℝ] ℝ) (f : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun u := T (f*u)
  map_add' u v := by rw [mul_add, map_add]
  map_smul' c u := by rw [mul_smul_comm, map_smul]; rfl

def jumped (T : (X → ℝ) →ₗ[ℝ] ℝ) (g : X) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun u := T (jump g u)
  map_add' u v := by
    rw [← map_add]
    congr 1
    ext x
    simp only [jump, Pi.add_apply]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp only [jump, Pi.smul_apply, smul_eq_mul, mul_sub]

structure Stable (H : X → Prop) (A : Set (X → ℝ)) (b : ℝ) : Prop where
  pos : 0 ≤ b
  unit : ∀ f ∈ A, ∀ x, |f x| ≤ 1
  shift : ∀ f ∈ A, ∀ g, (fun x => f (x*g)) ∈ A
  rule : ∀ g, H g → ∀ (T : (X → ℝ) →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K →
    (∀ f ∈ A, |T f| ≤ K) → ∀ f ∈ A, |T (jump g f)| ≤ b*K

def products (A B : Set (X → ℝ)) : Set (X → ℝ) :=
  {f | ∃ u ∈ A, ∃ v ∈ B, f = u*v}

theorem Stable.mul (ha : Stable H A b) (hb : Stable H B d) :
    Stable H (products A B) (b+d) where
  pos := add_nonneg ha.pos hb.pos
  unit := by
    rintro _ ⟨u,hu,v,hv,rfl⟩ x
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_one₀ (ha.unit _ hu x) (abs_nonneg _) (hb.unit _ hv x)
  shift := by
    rintro _ ⟨u,hu,v,hv,rfl⟩ g
    exact ⟨_,ha.shift _ hu g,_,hb.shift _ hv g,rfl⟩
  rule := by
    rintro g hg T K hK h _ ⟨u,hu,v,hv,rfl⟩
    have ea : ∀ f ∈ A, |leftProd T (fun x => v (x*g)) f| ≤ K := by
      intro f hf
      change |T (_*f)| ≤ _
      rw [mul_comm]
      exact h _ ⟨f,hf,_,hb.shift _ hv g,rfl⟩
    have eb : ∀ f ∈ B, |leftProd T u f| ≤ K :=
      fun f hf => h _ ⟨u,hu,f,hf,rfl⟩
    have de : jump g (u*v) = (fun x => v (x*g)) * jump g u + u * jump g v := by
      ext x
      simp only [jump, Pi.mul_apply, Pi.add_apply]
      ring
    rw [de, map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (ha.rule g hg _ _ hK ea _ hu) (hb.rule g hg _ _ hK eb _ hv))

#print axioms Stable.mul

end Probe

end YMCS.Level.PureGuard
