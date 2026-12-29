import SignedFiveWordJet
/-! Closed inverse-coupling cells, including both choices at ties. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

def scaleCount (q : Mesh 1) : ℝ := q.ref.val

def leftEnd (q : Mesh 1) := 4*scaleCount q - 2
def rightEnd (q : Mesh 1) := 4*scaleCount q + 2
def betaCell (q : Mesh 1) := Set.Icc (leftEnd q) (rightEnd q)

lemma ref_ge (q : Mesh 1) : 2 ≤ scaleCount q := by
  unfold scaleCount
  exact_mod_cast q.ref_count

lemma count_positive (q : Mesh 1) : 0 < scaleCount q := by linarith [ref_ge q]

lemma cell_pos (a : b ∈ betaCell q) : 0 < b := by
  have h := a.1
  unfold leftEnd at h
  linarith [ref_ge q]

lemma cell_in (q : Mesh 1) : beta 1 q.a ∈ betaCell q := by
  have v : |q.a * scaleCount q - 1| ≤ q.a/2 := q.nearest
  obtain ⟨u,e⟩ := abs_le.mp v
  rw [beta,mul_one]
  constructor
  · rw [leftEnd,le_div_iff₀ q.pos]
    linarith
  rw [rightEnd,div_le_iff₀ q.pos]
  linarith

lemma to_nearest (a : b ∈ betaCell q) :
    |4/b * (q.ref.val:ℝ) - 1| ≤ (4/b)/2 := by
  have p := cell_pos a
  obtain ⟨u,e⟩ := a
  unfold leftEnd scaleCount at u
  unfold rightEnd scaleCount at e
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def regrid (q : Mesh 1) (b : ℝ) (a : b ∈ betaCell q) : Mesh 1 where
  a := 4/b
  pos := div_pos (by norm_num) (cell_pos a)
  sides := q.sides
  counts := q.counts
  ref := q.ref
  ref_count := q.ref_count
  nearest := to_nearest a

lemma re_beta (a : b ∈ betaCell q) : beta 1 (regrid q b a).a = b := by
  have p := cell_pos a
  rw [beta,mul_one]
  change 4/(4/b) = b
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
