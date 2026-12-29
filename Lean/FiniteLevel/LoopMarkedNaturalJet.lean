import LoopMarkedColumn

/-!
# Product and reversal of equivariant SU(2) response maps
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction


structure HasRow (ε : ℝ) (F : (ι → T) → SU) (P : Map ι) : Prop where
  turns : natural P
  jet : ∀ X, Jet (fun z : ℝ => (F (z • X)).val) (Colour.lie (ε • P X))

variable {F K₁ : (ι → T) → SU} {P Q : Map ι}

omit [Fintype ι] in
lemma initial : HasRow ε (fun _ : ι → T => 1) 0 := by
  constructor
  · intro g X
    simp
  intro X
  have z : Colour.lie 0 = 0 := by
    simpa using Colour.times 0 (0:T)
  simp only [LinearMap.zero_apply,smul_zero,z]
  exact ⟨rfl,fun i j => hasDerivAt_const _ _⟩

omit [Fintype ι] in
lemma HasRow.mul (h : HasRow ε F P) (k : HasRow ε K₁ Q) :
    HasRow ε (fun X => F X * K₁ X) (P + Q) := by
  constructor
  · intro g X
    rw [LinearMap.add_apply,LinearMap.add_apply,h.turns,k.turns,map_add]
  intro X
  rw [LinearMap.add_apply,smul_add,Colour.plus]
  exact Prediction.prod (h.jet X) (k.jet X)

omit [Fintype ι] in
lemma HasRow.inv (h : HasRow ε F P) :
    HasRow ε (fun X => (F X)⁻¹) (-P) := by
  constructor
  · intro g X
    rw [LinearMap.neg_apply,LinearMap.neg_apply,h.turns,map_neg]
  intro X
  rw [LinearMap.neg_apply,smul_neg]
  have z (v : T) : Colour.lie (-v) = -Colour.lie v := by
    simpa using Colour.times (-1) v
  rw [z]
  exact Prediction.inverse (h.jet X)

lemma HasRow.integrated (h : HasRow ε F P) (k : HasRow ε K₁ Q) (hr : 0 < r)
    (i j u v : Color) :
    (∫ X, Colour.lie (ε • P X) i j * Colour.lie (ε • Q X) u v ∂product ι r) =
      (((ε^2) * factor r * pairing P Q : ℝ) : ℂ) * casimir i j u v :=
  tensor P Q h.turns k.turns hr i j u v

#print axioms initial
#print axioms HasRow.mul
#print axioms HasRow.inv
#print axioms HasRow.integrated
end YMCS.Torus.WilsonLoop.Marked.Ball

