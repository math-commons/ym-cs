import ForwardOnly
import SeriesWords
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
open YMCS.TreeQuotient (segment rev)

variable (U : Field M) (x : Site M)

lemma perm_closed {S : Type} [DecidableEq S] (B : Links (Site M) S SU)
    {p q : List S} (e : p.Perm q) : B.balanced (p ++ B.backward q) := by
  have back (i : S) : (B.backward q).count i = q.count (B.rev i) := by
    have z := List.count_map_of_injective q.reverse B.rev B.invol.injective (B.rev i)
    rw [B.invol i,List.count_reverse] at z
    exact z
  intro i
  rw [List.count_append,List.count_append,back,back,B.invol,e.count_eq,e.count_eq,add_comm]

theorem permute_paths {p q : List Dir} (e : p.Perm q) (h : flat r U) :
    op.d ((links U).along x p) ((links U).along x q) ≤
      ((p.length:ℝ)+q.length)^2 * √(2*r) := by
  apply (links U).across op x p q (sqrt_nonneg _)
  · rw [Links.endAt,Links.endAt,(e.map _).sum_eq]
  · exact perm_closed _ e
  · apply local_squares
    intro w _ i j
    apply Real.le_sqrt (norm_nonneg _) (by have := (db _).trans (h x i j); positivity) |>.mpr
    rw [wilson_norm]
    exact mul_le_mul_of_nonneg_left (h _ _ _) (by norm_num)

lemma path_detour (p q : List Dir) (h : flat r U) :
    op.d ((links U).along x (p ++ (q ++ rev p))) ((links U).along x q) ≤
      (2*((p.length:ℝ)+q.length))^2 * √(2*r) := by
  have z := permute_paths U x (List.perm_append_comm (l₁ := p) (l₂ := q)) h
  have m : (links U).endAt x (p ++ q) = (links U).endAt ((links U).endAt x q) p := by
    simp [Links.endAt,add_comm,add_left_comm]
  rw [← List.append_assoc,Links.join,m]
  change op.d (_ * (links U).along _ ((links U).backward p)) _ ≤ _
  rw [((links U).reverse_along _ p).1,← op.right ((links U).along ((links U).endAt x q) p),
    mul_assoc,inv_mul_cancel,mul_one,← Links.join]
  refine z.trans_eq ?_
  simp only [List.length_append,Nat.cast_add]
  ring

end
end YMCS.Torus.Vacuum.Forest
