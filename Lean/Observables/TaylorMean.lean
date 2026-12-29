import RowTests

/-!
# Collecting every tagged occurrence into the Taylor series of the mean
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Rows
open YMCS.Vertices YMCS.CountableRows Real Torus Torus.Vacuum
variable {ι α η Y : Type} {n : ℕ}
variable (V : Input ι α Colour.Triple ℂ) (W : Input ι η Colour.Triple ℂ)
    (g : η → Fin n) (P : Parameters)

variable [LinearOrder ι] [Fintype ι] [Countable α]
    (e : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (row : Row V P) (slack : P.t < P.u)
    (hit : TagMoment.Support V e tag) (hv : ∀ a, ‖v a‖ ≤ 1)
open TagMoment

open Occurrence AbsoluteSeries Evaluation
variable {J : Type} (a : α → J →₀ ℕ)
    [PseudoMetricSpace Y] [Finite Y] [DecidableEq Y] [DecidableEq α]
    {D : α → ℝ} {σ : ℝ} {p : ι → Y} {L : α → Finset Y} {b : J → Y}

omit [Countable α] [DecidableEq α] in
lemma decorated_term (i : Fin n) (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (m : α →₀ ℕ) :
    LocalTag.series V P e tag volume i (TaylorLog.decorate a u v) m =
      power u (Background.total a m) * LocalTag.series V P e tag volume i v m := by
  have h : power (TaylorLog.decorate a u v) m =
      power u (Background.total a m) * power v m := Background.evaluate a u hu v m
  simp only [LocalTag.series,LinearTag.one,LinearTag.value,h,mul_assoc,mul_ite,mul_zero]

include row slack hit in
theorem taylor_mean (i : Fin n) (hs : 0 ≤ σ)
    (nn : ∀ z, 0 ≤ D z) (inc : ∀ z, ∀ j ∈ V.S z, p j ∈ L z)
    (diam : ∀ z, ∀ y ∈ L z, ∀ w ∈ L z, dist y w ≤ D z)
    (weight : ∀ z, ‖v z‖ * exp (σ * D z) ≤ 1)
    (low : ∀ z, ∀ j ∈ (a z).support, b j ∈ L z) :
    ∃ X : A (J →₀ ℕ), SpatialCost.cost ((SpatialCost.actual p b hs).edge (e i) (e i)) X ≤
      (P.t/P.u)^2 ∧ ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1, test (character u hu) X =
      LocalTag.moment V P tag volume i (TaylorLog.decorate a u v) := by
  obtain ⟨_,s,w⟩ := LocalTag.update V P e tag volume Slice.triple_dim row slack hit i
    hs nn inc diam weight
  obtain ⟨X,price,key⟩ := Background.group a low p (e i) hs
    (LocalTag.series V P e tag volume i v) s.hasSum
  refine ⟨X,price.trans w,?_⟩
  intro u hu
  have f := (RootError.disk (TagStep.from_unit V v weight ∅) hs nn).1
  have h : ∀ z, ‖TaylorLog.decorate a u v z‖ ≤ 1 := fun z =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le _) (norm_nonneg _) (f z))
  have y := LinearTag.first V P e tag (TaylorLog.decorate a u v) volume Slice.triple_dim
    row slack hit h i
  exact (key u hu).unique (y.congr_fun (fun m => (decorated_term V P e tag v a i u hu m).symm))

#print axioms decorated_term
#print axioms taylor_mean

end YMCS.Marked.Rows
