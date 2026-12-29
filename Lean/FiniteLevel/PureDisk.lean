import SignalSetup
/-!
# One pure analytic disk and classical stages at every period, depth and positive coupling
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



def AllStages (l : ℕ+) (τ : ℝ) :=
  ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β →
    ∃ C A, Assembly.Inputs.Stage l τ n M β C A

theorem stages (p : SelectedDisk l τ L₀) : AllStages l τ := by
  obtain ⟨α,D,J,δ,v,_,_,_,_,g⟩ := p
  obtain ⟨_,_,R,D₀,σ,b,_,_,_,hb,_,f⟩ := g α v le_rfl
  obtain ⟨K,_,w⟩ := f α v le_rfl
  obtain ⟨ρ,_,u⟩ := w.exists
  obtain ⟨_,_,_,_,_,runs,_⟩ := u b hb le_rfl
  intro n M β r
  obtain ⟨C,A,G,q⟩ := runs n M β r
  exact ⟨C,A,reached v v q⟩

theorem choose_disk (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val → ∃ Z, SelectedDisk l τ Z := by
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
  exact ⟨_,selected_disk hl' ht e (h l t) y
    (Moving.Sequence.face_grow f (le_max_right Z D)) j c q⟩

#print axioms stages
#print axioms choose_disk

end YMCS.Pure
