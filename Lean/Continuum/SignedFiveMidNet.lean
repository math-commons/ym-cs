import SignedFiveMidGrid
/-! Every interval of the required width contains an admissible midpoint. -/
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

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

lemma mid_hit (δ : ℝ) (q : Mesh 1) (x : ℝ) (l : leftEnd q ≤ x)
    (u₀ : x + meshWidth δ q ≤ rightEnd q) :
    ∃ j : ℕ, j < 4 * samplesPerUnit δ q ∧ midBeta δ q j ∈ Set.Icc x (x+meshWidth δ q) := by
  let M := samplesPerUnit δ q
  let y := (x-leftEnd q)*M + (1/2:ℝ)
  let i := ⌊y⌋₊
  have p : 0 < (M:ℝ) := samples_pos δ q
  have g₀ : 0 ≤ y := by unfold y; have := sub_nonneg.mpr l; positivity
  have a : (i:ℝ) ≤ y := Nat.floor_le g₀
  have b₀ : y < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have c₀ : x + 1/(M:ℝ) ≤ rightEnd q := (add_le_add le_rfl (sample_fits δ q)).trans u₀
  have z : 1 ≤ (rightEnd q-x)*M := (div_le_iff₀ p).mp (by linarith)
  refine ⟨i,?_,?_,?_⟩
  · have d₀ : (i:ℝ) < 4*M := by
      unfold y leftEnd at a
      unfold rightEnd at z
      linarith
    exact_mod_cast d₀
  · rw [midBeta,← sub_le_iff_le_add',le_div_iff₀ p]
    unfold y at b₀
    linarith
  refine le_trans ?_ (add_le_add le_rfl (sample_fits δ q))
  rw [midBeta,← le_sub_iff_add_le',div_le_iff₀ p,sub_mul,add_mul,div_mul_cancel₀ _ p.ne']
  unfold y at a
  linarith

theorem midpoint_net (δ : ℝ) : CellNet δ (IsMidpoint δ) := by
  intro q x h₀ l
  obtain ⟨i,v,e⟩ := mid_hit δ q x h₀ l
  have a := mid_inside v
  have y : midBeta δ q i ∈ betaCell q := ⟨a.1.le,a.2.le⟩
  exact ⟨_,e,y,i,v,re_beta y⟩

end YMCS.Marked.Shell.LocalPhase
end
