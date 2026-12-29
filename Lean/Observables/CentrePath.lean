import UniformIteration
import SelectedDisk
import CertifiedSteps

/-!
# Densities on each particular Wilson history on a common disk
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


structure DiskData (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J ρ σ b L₀ : ℝ) : Prop where
  positive : 0 < b
  fits : Assembly.Fits R D₀ δ σ ρ
  inverse : Inverses l τ r D
  response : ResponseAt l τ h D K R D₀ δ ρ ((ρ*σ)*b)
  transition : TransitionAt l τ h ha D K R D₀ δ J ρ ((ρ*σ)*b)
  runs : Runs l τ h ha D K R D₀ δ J ρ ((ρ*σ)*b)
  selected : Selected l τ h D R D₀ δ b a L₀

variable (p : DiskData l τ h ha D K R D₀ δ J ρ σ b L₀)

include p in
lemma test (s : Stage l τ n (fine l M) β C F) (B : Branch l M β τ F) :
    Tested B h D R D₀ δ b := by
  obtain ⟨_,⟨T,Y,_,u⟩,_⟩ := p.selected s B
  exact ⟨T,Y,u⟩

include p in
theorem paid {A : Torus.Field N → ℝ} {U : Schur.Cov N}
    (s : Stage l τ n N β U A) : ∃ G, Carries h K ρ ((ρ*σ)*b) β A G := by
  induction s with
  | start N hb =>
    obtain ⟨_,_,G,w⟩ := p.runs 0 N _ hb
    cases w with
    | first _ _ e => exact ⟨_,e⟩
  | step prev B _ ih =>
    obtain ⟨G,g⟩ := ih
    obtain ⟨V,c,_⟩ := Tested.next B h G ha (Inputs.solved prev) p.positive p.fits
      p.inverse p.response p.transition g (test p prev B)
    exact ⟨V,c⟩

def CentreBound (l : ℕ+) (τ : ℝ) (h : 0 < r) (t Z : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
    {F : Torus.Field (fine l M) → ℝ},
    Stage l τ n (fine l M) β C F → ∀ B : Branch l M β τ F,
    ∃ Y, ReadsCenter B t Y ∧ Rows loc (rawMark l M) h.le Z Y

include p in
theorem raw {m Λ D₁ E q : ℝ}
    (e : EveryStep l τ h D K R D₀ δ ρ ((ρ*σ)*b) m Λ D₁ E q) :
    CentreBound l τ h ((ρ*σ)*b) (sizeAt l r D R E ((ρ*σ)*b)) := by
  intro n M β C F s B
  obtain ⟨G,g⟩ := paid p s
  have ok := Inputs.solved s
  obtain ⟨V,_,f⟩ := Tested.next B h G ha ok p.positive p.fits
    p.inverse p.response p.transition g (test p s B)
  obtain ⟨H,P,L,η,X,Z,_,_,_,_,_,_,_,_,_,_,c⟩ := attach_step B h G ok ha g e f
  exact ⟨_,c.point,c.price⟩

#print axioms test
#print axioms paid
#print axioms raw

end YMCS.Descent.Centre
