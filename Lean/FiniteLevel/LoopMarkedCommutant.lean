import LoopMarkedWard

/-!
# Signed singleton projection using two quaternion symmetries of the analytic lift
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

def Covariant (r : ℝ) (F : (ι → T) → Block) : Prop :=
  ∀ (g : SU), ((∃ a, g = halfturn a) ∨ g = wheel) →
    ∀ X ∈ Gibbs.box ι r, F (act g X) = g.val * F X * (g⁻¹).val

lemma flip_entry (B : Block) (i j : Color) (h : i ≠ j) :
    ((halfturn 0).val * B * ((halfturn 0)⁻¹).val) i j = -(B i j) := by
  rw [inv_adjugate]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [halfturn,generator,Colour.lie,algebra,unit,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,show (0:Axis) ≠ 2 by decide]
    ring_nf
    simp [Complex.I_sq]

lemma swap_entry (B : Block) :
    ((halfturn 1).val * B * ((halfturn 1)⁻¹).val) 0 0 = B 1 1 := by
  rw [inv_adjugate]
  simp [halfturn,generator,Colour.lie,algebra,unit,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,show (1:Axis) ≠ 2 by decide]

def average (r : ℝ) (D : (ι → T) → ℂ) (F : (ι → T) → Block) : Block :=
  Matrix.of fun i j => response r D (fun X => F X i j)

theorem scalar_average {F : (ι → T) → Block} (hr : 0 < r) (e : Covariant r F)
    (D : (ι → T) → ℂ) (p : ∀ a X, D (act (halfturn a) X) = D X) :
    average r D F = ((average r D F).trace/2) • (1:Block) := by
  have a (i j : Color) (h : i ≠ j) : average r D F i j = 0 := by
    have u := response_act hr (halfturn 0) D (fun X => F X i j) (p 0)
    have v : average r D F i j = -(average r D F i j) := by
      change response r D (fun X => F X i j) = -response r D (fun X => F X i j)
      nth_rw 1 [← u]
      unfold response
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [(Gibbs.cube (I:=ι) (volume : Measure T) hr).full] with X hX
      rw [e _ (Or.inl ⟨0,rfl⟩) _ hX,flip_entry _ _ _ h,mul_neg]
    linear_combination v / 2
  have b : average r D F 0 0 = average r D F 1 1 := by
    have u := response_act hr (halfturn 1) D (fun X => F X 0 0) (p 1)
    refine u.symm.trans ?_
    apply integral_congr_ae
    filter_upwards [(Gibbs.cube (I:=ι) (volume : Measure T) hr).full] with X hX
    rw [e _ (Or.inl ⟨1,rfl⟩) _ hX,swap_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two,b,a 0 1 (by decide),a 1 0 (by decide)]

include mv adm in
theorem signed_scalar (src : ExactSource s E t b ε δ G)
    (W : CoreForm E t 0) {F : Modes l M → Block} (f : Covariant (δ/ε) F) :
    average (δ/ε) (signedPacket W G ε (δ/ε)) F =
      ((average (δ/ε) (signedPacket W G ε (δ/ε)) F).trace/2) • (1:Block) :=
  scalar_average (div_pos (physical_disc src).2.1 (physical_disc src).1) f _
    (fun a => packet_act mv adm W (halfturn a))

#print axioms flip_entry
#print axioms swap_entry
#print axioms scalar_average
#print axioms signed_scalar
end YMCS.Torus.WilsonLoop.Marked.Ball

