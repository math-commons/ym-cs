import CentrePath

/-!
# Uniform positive radius for the true stationary Taylor series
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Centre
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


def AnalyticCentres (l : ℕ+) (τ : ℝ) :=
  ∃ r, ∃ h : 0 < r, ∃ t Z, 0 < t ∧ 0 < Z ∧ CentreBound l τ h t Z

lemma from_disk (ht : 0 < τ) (hl : 2 ≤ l.val) (p : SelectedDisk l τ L₀) :
    AnalyticCentres l τ := by
  obtain ⟨α,D,J,δ,v,_,_,_,_,g⟩ := p
  obtain ⟨γ,m,Λ,D₁,E,q,u,y⟩ := Moving.choose l ht
  let r := min α γ
  have h : 0 < r := lt_min v u
  obtain ⟨_,iv,R,D₀,σ,b,d,e,_,hb,_,f⟩ := g r h (min_le_left _ _)
  obtain ⟨K,_,w⟩ := f r h le_rfl
  obtain ⟨ρ,⟨fit,ok⟩,ch⟩ := (w.and (y r h (min_le_right _ _) D K R D₀ d e)).exists
  obtain ⟨ht',lt,_,a,c,h₁,h₂⟩ := ok b hb le_rfl
  have disk : DiskData l τ h h D K R D₀ δ J ρ σ b L₀ :=
    ⟨hb,fit,iv,a,c,h₁,h₂⟩
  have q' : CentreBound l τ h ((ρ*σ)*b) (sizeAt l r D R E ((ρ*σ)*b)) :=
    raw disk (Moving.every h hl ch fit ht' lt)
  refine ⟨r,h,_,max 1 (sizeAt l r D R E ((ρ*σ)*b)),ht',
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n M β C F s B
  obtain ⟨Y,v,z⟩ := q' s B
  exact ⟨Y,v,fun i => (z i).trans (le_max_right _ _)⟩

theorem uniform_centres (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val → AnalyticCentres l τ := by
  obtain ⟨L₁,k⟩ := uniform_iteration ht
  obtain ⟨μ,D,u,w,a⟩ := four_G ht
  obtain ⟨γ,Z,p,z,g⟩ := Assembly.Smoothing.MatrixData.Axial.uniform_links ht w.le
  obtain ⟨L₂,h⟩ := Criterion.unbounded Z z
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl big
  have hl' : 2 ≤ l.val := by omega
  obtain ⟨v,t⟩ := max_lt_iff.mp big
  obtain ⟨_,_,c,q,_⟩ := k l o hl v
  have e := lt_min p u
  have f : FaceTest l τ (min γ μ) D := face_cut (min_le_right _ _) (a l o hl)
  have y : Smooth l τ (min γ μ) (Z/l.val) := g hl' e (min_le_left _ _) f
  have j : Z / l.val ≤ max Z D * Ward.Path.ratio l := by
    rw [div_eq_mul_inv,Ward.Path.ratio]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact from_disk ht hl' (selected_disk hl' ht e (h l t) y
    (Moving.Sequence.face_grow f (le_max_right Z D)) j c q)

#print axioms from_disk
#print axioms uniform_centres

end YMCS.Descent.Centre
