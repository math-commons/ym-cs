import WModeTone
/-! Uniformly approximate continuous functions on the product circle by finite sums of fixed waves. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

def pair : C(UnitAddTorus (Fin 2),Area) :=
  ⟨fun x => (x 0,x 1),by fun_prop⟩
def vector : C(Area,UnitAddTorus (Fin 2)) :=
  ⟨fun x => ![x.1,x.2],by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩

lemma on_vector (m : Index) :
    (UnitAddTorus.mFourier m).comp vector = wave m := by
  ext x
  simp only [ContinuousMap.comp_apply,UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two]
  rfl

def polynomials : Submodule ℂ C(Area,ℂ) := Submodule.span ℂ (Set.range wave)

lemma restrict_poly (f : C(UnitAddTorus (Fin 2),ℂ))
    (e : f ∈ Submodule.span ℂ (Set.range UnitAddTorus.mFourier)) : f.comp vector ∈ polynomials := by
  induction e using Submodule.span_induction with
  | mem x h =>
    obtain ⟨m,rfl⟩ := h
    rw [on_vector]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => exact polynomials.zero_mem
  | add _ _ _ _ x y => exact polynomials.add_mem x y
  | smul r _ _ x => exact polynomials.smul_mem r x

theorem approximate (F : C(Area,ℂ)) {ε : ℝ} (e : 0 < ε) :
    ∃ P ∈ polynomials, ∀ x, ‖F x - P x‖ ≤ ε := by
  have w : F.comp pair ∈ (Submodule.span ℂ (Set.range UnitAddTorus.mFourier)).topologicalClosure :=
    by rw [UnitAddTorus.span_mFourier_closure_eq_top];trivial
  obtain ⟨f,p,s⟩ := Metric.mem_closure_iff.mp w ε e
  refine ⟨f.comp vector,restrict_poly f p,fun x => ?_⟩
  rw [dist_eq_norm] at s
  exact ((F.comp pair - f).norm_coe_le_norm (vector x)).trans s.le

#print axioms approximate

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
