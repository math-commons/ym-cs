import LocalJetResponse
import TaylorMean
/-!
# An anchored Taylor series for the signed connected pair with spatial saving
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Marked.Rows MeasureTheory
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Occurrence YMCS.AbsoluteSeries YMCS.Evaluation
open YMCS.TagMoment
variable {ι α Y : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (j : Fin 2 ↪ ι) (tag : α → Option (Fin 2)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))
    (hit : Support V j tag)
variable {J : Type} (a : α → J →₀ ℕ)
    [PseudoMetricSpace Y] [Finite Y] [DecidableEq Y] [DecidableEq α]
    {D : α → ℝ} {σ ρ : ℝ} {p : ι → Y} {L : α → Finset Y} {b : J → Y}

def pairMoment (u : J → ℂ) :=
  let w := TaylorLog.decorate a u v
  let Q := twice P s
  connected (nu ι Colour.Triple Q volume) (density V Q tag w)
    (F V Q tag w 0) (F V Q tag w 1)

omit [Countable α] [DecidableEq α] in
lemma decorated (u : J → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) (m : α →₀ ℕ) :
    selection V P j tag (TaylorLog.decorate a u v) s volume m =
      power u (Background.total a m) * selection V P j tag v s volume m := by
  have h : power (TaylorLog.decorate a u v) m =
      power u (Background.total a m) * power v m := Background.evaluate a u hu v m
  simp only [selection,two,panel,h,mul_assoc,mul_ite,mul_zero]

include row hit in
theorem taylor_pair (hs : 0 ≤ σ) (hr : 0 ≤ ρ)
    (nn : ∀ z, 0 ≤ D z) (inc : ∀ z, ∀ k ∈ V.S z, p k ∈ L z)
    (diam : ∀ z, ∀ y ∈ L z, ∀ w ∈ L z, dist y w ≤ D z)
    (rate : ∀ z, ‖v z‖ * Real.exp ((σ+ρ) * D z) ≤ 1)
    (low : ∀ z, ∀ k ∈ (a z).support, b k ∈ L z) :
    ∃ X : A (J →₀ ℕ), SpatialCost.cost ((SpatialCost.actual p b hs).edge (j 0) (j 0)) X ≤
      Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (P.t/(half P s).u)^2 ∧
      ∀ u : J → ℂ, ∀ hu : ∀ k, ‖u k‖ ≤ 1, test (character u hu) X =
      pairMoment V P tag v s a u := by
  obtain ⟨g,w⟩ := pair_cost V P j tag v s volume Slice.triple_dim row hit nn inc diam rate hs hr
  obtain ⟨X,price,key⟩ := Background.group a low p (j 0) hs
    (selection V P j tag v s volume) g.hasSum
  refine ⟨X,price.trans w,?_⟩
  intro u hu
  have f := (RootError.disk (TagStep.from_unit V v rate ∅) (add_nonneg hs hr) nn).1
  have h : ∀ z, ‖TaylorLog.decorate a u v z‖ ≤ 1 := fun z =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le _) (norm_nonneg _) (f z))
  have y := actual_pair V P j tag (TaylorLog.decorate a u v) s volume Slice.triple_dim row h hit
  exact (key u hu).unique (y.congr_fun fun m => (decorated V P j tag v s a u hu m).symm)

#print axioms decorated
#print axioms taylor_pair

end YMCS.Curvature.Jet
