import PureDisk
/-!
# A single odd scale with a summable fifth-order tail and contracting curl differences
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



open YMCS.Descent.First

structure Uniform (l : ℕ+) (τ Z D : ℝ) : Prop where
  large : 32 ≤ l.val
  odd : Odd l.val
  base : 0 ≤ Z
  pos : 0 < D
  stages : AllStages l τ
  disk : ∃ Z₀, SelectedDisk l τ Z₀
  centres : Centre.AnalyticCentres l τ
  interpolation : ∃ μ : ℝ, 0 < μ ∧ Interpolation l τ Z μ
  differences : ∃ μ : ℝ, 0 < μ ∧ DifferenceTest l τ μ D
  tail : (l.val:ℝ)^4 * ((Z+1)/l.val)^5 < 1/2
  short : Real.exp 3 * D / (l.val:ℝ) < 1/2

theorem scale (ht : 0 < τ) :
    ∃ Z D L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → Uniform l τ Z D := by
  obtain ⟨Z,L,z,u⟩ := Stokes.full_interpolation ht (Flux.uniform_links ht)
  obtain ⟨μ,D,v,b,w⟩ := first_difference ht
  obtain ⟨A,a⟩ := choose_disk ht
  refine ⟨Z,D,max (max L A) (max (2*(Z+1)^5) (2*(Real.exp 3*D))),?_⟩
  intro l o g s
  obtain ⟨x,y⟩ := max_lt_iff.mp s
  obtain ⟨e,f⟩ := max_lt_iff.mp x
  obtain ⟨t,h⟩ := max_lt_iff.mp y
  obtain ⟨B,q⟩ := a l o (by omega) f
  have p : (0:ℝ) < l.val := by positivity
  refine ⟨g,o,z,b,stages q,⟨B,q⟩,Centre.from_disk ht (by omega) q,u l o g e,
    ⟨μ,v,w l o (by omega)⟩,?_,(div_lt_iff₀ p).mpr (by linarith only [h])⟩
  have eq : (l.val:ℝ)^4 * ((Z+1)/l.val)^5 = (Z+1)^5/l.val := by field_simp
  rw [eq]
  exact (div_lt_iff₀ p).mpr (by linarith only [t])

#print axioms scale

end YMCS.Pure
