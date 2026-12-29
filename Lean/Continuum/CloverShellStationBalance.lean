import CloverShellStationTransport
/-! A one-edge discrepancy of the shortest paths closes exactly in the integer lift before meeting the opposite seam. -/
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
open YMCS.Ward.Path (offset close changes unchanged)
variable {o x y : Site M} {i : Axis}
open YMCS.Ward.Path (actualGrid locate)

lemma net_closed (V : Field M) (p q : List Dir)
    (h : ∀ i, (p.count (i,false) : ℤ) - p.count (i,true) =
      (q.count (i,false) : ℤ) - q.count (i,true)) :
    (links V).balanced (p ++ (links V).backward q) := by
  have b (i : Dir) : ((links V).backward q).count i = q.count ((links V).rev i) := by
    have z := List.count_map_of_injective q.reverse _ (links V).invol.injective ((links V).rev i)
    rw [(links V).invol i,List.count_reverse] at z
    exact z
  have eq : (instBEqOfDecidableEq : BEq Dir) = (inferInstance : BEq Dir) := by
    have uniq : ∀ (a b : BEq Dir), @LawfulBEq Dir a → @LawfulBEq Dir b → a = b := by
      rintro ⟨a⟩ ⟨b⟩ h k
      congr 1
      funext i j
      have u := @beq_iff_eq Dir ⟨a⟩ h i j
      have v := @beq_iff_eq Dir ⟨b⟩ k i j
      exact Bool.eq_iff_iff.mpr (u.trans v.symm)
    exact uniq _ _ inferInstance inferInstance
  unfold Links.balanced
  rw [eq]
  rintro ⟨i,w⟩
  rw [List.count_append,List.count_append,b,b,(links V).invol]
  have e := h i
  cases w <;> simp only [links,Bool.not_true,Bool.not_false] <;> omega

lemma short_balanced (V : Field M) (h : close o x i) :
    (links V).balanced ((shortWord o x ++ [(i,false)]) ++
      (links V).backward (shortWord o (x + Prediction.d M i))) := by
  apply net_closed
  intro j
  rw [short_net]
  have e := short_net o x j
  by_cases u : j = i
  · subst j
    rw [changes o x i h]
    simp
    omega
  rw [unchanged o x u]
  simp [Ne.symm u]
  exact e

lemma short_dist (o x : Site M) : ((shortWord o x).length:ℝ) = dist (locate x) (locate o) := by
  change _ = |(1:ℝ)| * YMCS.Ward.Path.length x o
  rw [abs_one,one_mul,YMCS.Ward.Path.length,Fin.sum_univ_three,short_length]
  push_cast
  rfl

end
end YMCS.Torus.Vacuum.Forest
