import CloverShellInteriorFree
/-! The support of each free-link integral stays in the smaller-link chart with the precise room needed for the next finer step. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

lemma restored_near {z : Moving l M} (h : z ∈ (coreWindow l M B).fiber V) :
    NearSpread (restore l M z) V 1 B := by
  have t : (coreCut l M B).accept (restore l M z) V ≠ 0 := h
  obtain ⟨f,_,o⟩ := inside_core t
  have y := o.projected f
  have k := on_restore z
  rw [Window.fixes k] at y
  exact ⟨k,by simpa only [one_mul] using y⟩

lemma restored_small (hl : 32 ≤ l.val) (h : (l.val:ℝ) ≤ B) (b : 0 < slack l s B)
    (v : Small (slack l s B) V) {z : Moving l M} (u : z ∈ (coreWindow l M B).fiber V) :
    0 < slack l s (l.val*B) ∧ Small (slack l s (l.val*B)) (restore l M z) := by
  have a := restored_near u
  have j : 1 < B := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < l.val)) h
  have p := free_pos l j
  have e : freeLimit l (radius B) (radius B) + slack l s B ≤ slack l s (l.val*B) := by
    unfold slack
    linarith only [free_half hl h]
  refine ⟨(add_pos p b).trans_le e,?_⟩
  intro i
  refine ((op.triangle _ (spread l V i) _).trans_lt
    (add_lt_add_of_le_of_lt ?_ ?_)).trans_le e
  · simpa only [one_mul] using a.2 i
  · simp only [spread]
    split
    · exact v _
    rwa [op.zero]

end
end YMCS.Torus.Vacuum.Forest
