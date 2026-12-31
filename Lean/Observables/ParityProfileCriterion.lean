import ParityProfileSignal
/-!
# Reading all accumulation values and testing for a strict negative margin
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


namespace Profile
variable {S r hL} {hg : 0 < g}

variable (hl : 2 < l.val) (small : L*g/4 ≤ 1) (D : Run S r hL hg v P)
include hl small

theorem convergence_iff (x : ℝ) :
    Tendsto (curve hL hg v l) atTop (𝓝 x) ↔
      ∀ m y, Limit D m y → total y = x := by
  constructor
  · exact fun h _ _ e => tendsto_nhds_unique e.response (h.comp e.unbounded)
  intro h
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨y,f,_,e⟩ := extract hl small D ha
  rw [← h _ _ e]
  exact ⟨f,e.response⟩

theorem sign_iff :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ u in atTop, curve hL hg v l u ≤ -ε) ↔
      ∃ m y, Limit D m y ∧ ∃ b, subtotal y b < -bound l (coefficient r g) b := by
  constructor
  · rintro ⟨ε,p,freq⟩
    obtain ⟨a,h,k⟩ := extraction_of_frequently_atTop freq
    obtain ⟨y,j,_,e⟩ := extract hl small D h.tendsto_atTop
    have neg := le_of_tendsto e.response (Eventually.of_forall (fun i => k (j i)))
    exact ⟨_,y,e,(e.negative_iff hl.le).mp (neg.trans_lt (neg_neg_of_pos p))⟩
  rintro ⟨m,y,e,t⟩
  have h := (e.negative_iff hl.le).mpr t
  refine ⟨-total y/2,by linarith,?_⟩
  have w := e.response.eventually (ge_mem_nhds (show total y < -(-total y/2) by linarith))
  apply frequently_atTop.mpr
  intro n
  obtain ⟨i,b,k⟩ := ((e.unbounded.eventually (eventually_ge_atTop n)).and w).exists
  exact ⟨m i,b,k⟩

#print axioms convergence_iff
#print axioms sign_iff
end Profile
end YMCS.Torus.ParityClover.Grid
end
