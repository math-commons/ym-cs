import CloverShellInteriorFrames
/-! A single choice of the terminal frame induces compatible small representatives at every earlier grid for every accepted history. -/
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

def Framed (l : ℕ+) (s : ℝ) : ℕ → ℝ → {M : Shape} → Field M → Frames M → Prop
  | 0, _, _, V, g => Small s (rotate g V)
  | n+1, B, M, V, g => Small s (rotate g V) ∧
      ∀ U : Field (fine l M), (coreCut l M B).accept U V ≠ 0 →
        OnTree l M (rotate (carryFrame g U) U) ∧
        (∀ i, op.d (rotate (carryFrame g U) U i) (spread l (rotate g V) i) ≤
          freeLimit l (radius B) (radius B)) ∧
        Framed l s n (l.val*B) U (carryFrame g U)

theorem framed_all (hl : 32 ≤ l.val) (n : ℕ) (h : (l.val:ℝ) ≤ B)
    (g : Frames M) (b : 0 < slack l s B) (v : Small (slack l s B) (rotate g V)) :
    Framed l s n B V g := by
  have a : 1 < (l.val:ℝ) := by exact_mod_cast (by omega : 1 < l.val)
  induction n generalizing M B with
  | zero =>
    exact small_mono v (sub_le_self _ (mul_nonneg zero_le_two (free_pos l (a.trans_le h)).le))
  | succ n ih =>
    refine ⟨small_mono v (sub_le_self _ (mul_nonneg zero_le_two
      (free_pos l (a.trans_le h)).le)),fun U e => ⟨carryFrame_tree g U,carryFrame_spread g e,?_⟩⟩
    obtain ⟨p,t⟩ := carryFrame_small hl h g b v e
    have u := le_mul_of_one_le_left (zero_lt_one.trans (a.trans_le h)).le a.le
    exact ih (h.trans u) (carryFrame g U) p t

theorem small_history (hl : 32 ≤ l.val) (z : 0 < s) :
    ∃ m : ℕ, ∀ᶠ B : ℝ in atTop, ∀ {M : Shape}, Tall m M →
      ∀ V : Field M, flat (radius B) V →
        ∃ g : Frames M, ∀ n, Framed l s n B V g := by
  obtain ⟨m,d,j,h⟩ := GaugeCover.input (s/2) (half_pos z)
  refine ⟨m,?_⟩
  filter_upwards [eventually_ge_atTop (l.val:ℝ),radius_zero.eventually (gt_mem_nhds j),
    (relative_limit l).eventually (gt_mem_nhds (by positivity : 0 < s/4))]
    with B y v u M tall V f
  obtain ⟨g,q⟩ := h M tall V (fun x i k => (f x i k).trans v.le)
  have b : s/2 ≤ slack l s B := by unfold slack; linarith only [u]
  exact ⟨g,fun n => framed_all hl n y g ((half_pos z).trans_le b) (small_mono q b)⟩

end
end YMCS.Torus.Vacuum.Forest
