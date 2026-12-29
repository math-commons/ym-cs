import LoopTimeCorridorSplit
/-!
# Half-space geometry for the moving Wilson packet
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m h q : ℤ}

variable (D : ℕ → Spatial (Bath.volume i)) {w : Tape ℤ}

def Fits (w : Tape ℤ) (d : ℤ) := ∀ x ∈ w, 0 ≤ d+x.1 ∧ x.1 < 0

lemma as_read (d : ℤ) (w : Tape ℤ) :
    tr d (i:=i) (read D w) = read D (move d w) := funext fun U => (read_move _ _ _ U).symm

lemma safe_read (h : ∀ x ∈ w, 0 ≤ x.1 ∧ x.1 < length i) :
    Safe (i:=i) (read D w) := by
  refine ⟨read_cont _ _,read_fill _ _ (fun y u => ?_)⟩
  rw [size]
  have b := h y u
  omega

lemma wire_position (r : q+q ≤ length i) (a : Fits w d) (p : d ≤ k) (s : k ≤ q) :
    Safe (i:=i) (tr k (read D w)) := by
  rw [as_read]
  apply safe_read
  intro x e
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp e
  have v := a y h
  change 0 ≤ y.1+k ∧ y.1+k < length i
  omega

lemma wire_opposite (r : q+q ≤ length i) (a : Fits w d) (p : d ≤ q) (v : 0 < q) :
    Safe (i:=i) (tr q (twin (tr q (read D w)))) := by
  rw [as_read,read_double,as_read,move_append,reverse_move,move_move,move_move,
    neg_add_cancel,move_zero]
  apply safe_read
  intro x e
  rcases List.mem_append.mp e with g|g
  · obtain ⟨y,h,rfl⟩ := List.mem_map.mp g
    have b := a y h
    change 0 ≤ -y.1 ∧ -y.1 < length i
    omega
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp g
  have b := a y h
  change 0 ≤ y.1+(q+q) ∧ y.1+(q+q) < length i
  omega

lemma first (w : Tape ℤ) (u : w ≠ []) : ∃ x ∈ w, ∀ y ∈ w, x.1 ≤ y.1 := by
  obtain ⟨x,h⟩ := w.exists_mem_of_ne_nil u
  obtain ⟨y,b,c⟩ := w.toFinset.exists_min_image Prod.fst ⟨x,List.mem_toFinset.mpr h⟩
  exact ⟨y,List.mem_toFinset.mp b,fun t d => c t (List.mem_toFinset.mpr d)⟩

lemma attach_at (x : ℤ × ℕ) (u v : Tape ℤ) (f : Obs i) :
    tr (-x.1) (read D (u ++ x::v) * f) =
    attach i (D x.2) (tr (-x.1) (read D (u++v) * f)) := by
  funext U
  simp only [tr_mul,as_read,move,retime_append,retime_cons,read_append,read_cons,
    attach,Pi.mul_apply,add_neg_cancel,Int.cast_zero]
  ring

end Corridor
end Mixed

#print axioms Mixed.Corridor.as_read
#print axioms Mixed.Corridor.safe_read
#print axioms Mixed.Corridor.wire_position
#print axioms Mixed.Corridor.wire_opposite
#print axioms Mixed.Corridor.first
#print axioms Mixed.Corridor.attach_at

end YMCS.Torus.WilsonLoop.Time
