import PureRow
/-!
# An actual scale choice for all the weighted physical curl estimates
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Pure

open YMCS YMCS.Descent
open Filter Topology Finset Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows Torus.Vacuum.Slice.ScoreRows.Propagation
open Conversion Assembly Assembly.Inputs Assembly.Moving Assembly.Criterion Assembly.Smoothing.MatrixData
open YMCS.ImplicitRows YMCS.SpatialCost YMCS.RowSubstitution
open scoped Classical
variable {l : ℕ+} {M N : Shape}
    {β τ ρ r a K R D D₀ δ σ b J L₀ t : ℝ}
    {h : 0 < r} {ha : 0 < a}
    {C : Schur.Cov (fine l M)} {F : Torus.Field (fine l M) → ℝ}
    {n : ℕ}



open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Descent.First YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {k : ℤ} {p : Setup l τ k} {μ : ℝ} {B : Branch l M β τ F}
  {X : Site M → ℝ} {U V G : ℝ}

structure Family (p : Setup l τ k) (μ D G : ℝ) : Prop where
  gain : Real.exp 3 * D / l.val ≤ 1/2
  pos : 0 ≤ G
  fit : p.s₂.r ≤ μ
  small : p.s₂.r ≤ 1
  edges : ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
    {F : Torus.Field (fine l M) → ℝ}, Assembly.Inputs.Stage l τ n (fine l M) β C F →
      ∀ B : Branch l M β τ F, FaceForm p B G ∧ DifferenceExtension B μ D

theorem families (ht : 0 < τ) :
    ∃ Z D L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      Uniform l τ Z D ∧
      ∃ (p : Setup l τ 0) (μ G : ℝ), Family p μ D G ∧ IntervalTests p := by
  obtain ⟨Z,D,L,h⟩ := scale ht
  obtain ⟨L',s⟩ := Signal.actual ht
  refine ⟨Z,D,max L L',?_⟩
  intro l o m y
  obtain ⟨x,b⟩ := max_lt_iff.mp y
  have row := h l o m x
  obtain ⟨μ,u,q⟩ := row.differences
  obtain ⟨r,j,G,v,g⟩ := row.interpolation
  obtain ⟨S,p,_,a,_⟩ := s l o m b 0 _ (choose_rate (lt_min u j))
  obtain ⟨z,e⟩ := le_min_iff.mp p
  obtain ⟨f,c⟩ := le_min_iff.mp z
  refine ⟨row,S.setup,μ,G,⟨row.short.le,v,f,e,?_⟩,a⟩
  intro n M β C F t B
  obtain ⟨_,_,_,o⟩ := g t B
  exact ⟨(o S.setup c).2,q n M β C F t B⟩

variable {v : Row M}

theorem Family.propagate (a : Family p μ D G) (w : Bounds X v U V)
    (e : Soft p X) (h : Assembly.Inputs.Stage l τ n (fine l M) β C F)
    (B : Branch l M β τ F) (y : 0 ≤ V) :
    Bounds (X ∘ parent l M) (liftAt B v) ((U+G*V)/(l.val:ℝ)^2) (V/2/(l.val:ℝ)^2) := by
  have z := a.edges h B
  constructor
  · intro x
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact w.face e z.1 y x
  intro u x
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact w.change e z.2 y a.fit a.small a.gain u x

#print axioms families
#print axioms Family.propagate

end YMCS.Pure
