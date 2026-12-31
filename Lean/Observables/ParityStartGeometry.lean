import ParitySignedStart
/-!
# Genuine first cuts for the diagonal and shear meshes

Select one blocking ratio and one signed construction before taking
either the fine mesh limit or the short-distance limit.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

variable (S : LadderScheme l τ 1) (m : ℕ+) (j : ℕ) (hL : 0 < L)

def onGrid (g : ℝ) :=
  ∃ M : Shape, (grid m j hL).sides = Cells.fine l M ∧
    Nonempty (Bare.FirstCut S.setup S.rate S.bound M (beta g (grid m j hL).a))

theorem reaches {r : ℕ+} (a : available S L g r) (u w : ℕ) (hw : 0 < w) :
    onGrid S (separationIndex r l u) (meshIndex l w) hL g := by
  obtain ⟨M,e,c⟩ := a (u+w) (by omega)
  refine ⟨M,?_,?_⟩
  · funext i
    apply Subtype.ext
    exact (mesh_count r l u w).trans (e i).symm
  change Nonempty (Bare.FirstCut _ _ _ _
    (4 / (L / (count (separationIndex r l u) (meshIndex l w):ℝ) * g)))
  rw [mesh_count,Nat.cast_mul,Nat.cast_pow]
  have eq : 4 / (L / ((l.val:ℝ)^(u+w) * (topCount r).val) * g) =
      stop L g r * (l.val:ℝ)^(u+w) := by
    unfold stop
    rw [div_mul_eq_div_div,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  rw [eq]
  exact c

theorem arbitrarily_fine (hl : 2 ≤ l.val) {r : ℕ+} (a : available S L g r) :
    ∃ᶠ m in atTop, ∃ᶠ j in atTop, onGrid S m j hL g := by
  refine (short_separation hl r).frequently ?_
  apply Eventually.frequently
  filter_upwards with u
  refine (fine_mesh hl).frequently ?_
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with w hw
  exact reaches S hL a u w hw

theorem initial_scheme (ht : 0 < τ) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1), 32 ≤ l.val ∧
      SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀ := by
  obtain ⟨T,h⟩ := joint_sources ht
  obtain ⟨n,hn⟩ := exists_nat_gt T
  let l : ℕ+ := ⟨2*(n+16)+1,by omega⟩
  have odd : Odd l.val := ⟨n+16,rfl⟩
  have hl : 32 ≤ l.val := by change 32 ≤ 2*(n+16)+1; omega
  have t : T < l.val := hn.trans_le (by exact_mod_cast (show n ≤ 2*(n+16)+1 by omega))
  obtain ⟨S,_,_,z⟩ := h l odd hl t 1 (fun _ _ => True)
    ⟨1,zero_lt_one,fun _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => trivial⟩⟩
  exact ⟨l,S,hl,z⟩

#print axioms reaches
#print axioms arbitrarily_fine
#print axioms initial_scheme
end YMCS.Torus.ParityClover.Grid
end
