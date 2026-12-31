import ParityShadeIndices
/-!
# Indexing a band by a fixed finite set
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


variable {n : ℕ}

def place (e : n+1 = u+w) (hu : b ≤ u) (hw : b ≤ w) (i : Fin (2*b)) : Fin (n+1) :=
  ⟨w-b+i.val,by omega⟩

lemma middle_sum (e : n+1 = u+w) (hu : b ≤ u) (hw : b ≤ w) (f : Fin (n+1) → ℝ) :
    ∑ i ∈ middle n w b, f i = ∑ j : Fin (2*b), f (place e hu hw j) := by
  symm
  apply Finset.sum_bij (fun j _ => place e hu hw j)
  · intro j _
    simp only [middle,mem_filter,mem_univ,true_and,place]
    omega
  · intro i _ j _ h
    have a := congrArg Fin.val h
    simp only [place] at a
    exact Fin.ext (by omega)
  · intro i hi
    simp only [middle,mem_filter,mem_univ,true_and] at hi
    refine ⟨⟨i.val-(w-b),by omega⟩,mem_univ _,Fin.ext ?_⟩
    simp only [place]
    omega
  exact fun _ _ => rfl

def position (l : ℕ+) (i : Fin (2*b)) := 2*(l.val:ℝ)^(2*b-1-i.val)/(l.val:ℝ)^b

lemma place_scale (hg : 0 < g)
    (h : CloverRun (separationIndex v l u) (meshIndex l w) hL P g) (n : h.n+1 = u+w)
    (endpt : (h.T (Fin.last h.n)).output = stop L g v) (e : tracked S r hL h)
    (hu : b ≤ u) (hw : b ≤ w) (i : Fin (2*b)) :
    h.x (place n hu hw i) = position l i := by
  rw [lattice_scale S r hL hg h endpt e,position,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add]
  simp only [place]
  congr 2
  omega

#print axioms middle_sum
#print axioms place_scale
end YMCS.Torus.ParityClover.Grid
end
