import ParityProfileTail
/-!
# Simultaneous subsequence selection for every fixed shell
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
abbrev Array3 := ℕ → Fin 3 → ℝ

def subtotal (x : Array3) (b : ℕ) := ∑ j, ∑ n ∈ range b, x n j

def total (x : Array3) := ∑ j, ∑' n, x n j

lemma selection (x : ℕ → Array3) (B : ℕ → ℝ) {E : ℕ → ℝ}
    (h : Tendsto E atTop (𝓝 0)) (price : ∀ u b j, |x u b j| ≤ B b + E u) :
    ∃ (y : Array3) (a : ℕ → ℕ), StrictMono a ∧
      (∀ b j, Tendsto (fun n => x (a n) b j) atTop (𝓝 (y b j))) ∧
      ∀ b j, |y b j| ≤ B b := by
  obtain ⟨N,d⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds zero_lt_one))
  have C : IsCompact {z : Array3 | ∀ b j, z b j ∈ Set.Icc (-(B b+1)) (B b+1)} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  have k (n : ℕ) : x (n+N) ∈ {z : Array3 | ∀ b j, z b j ∈ Set.Icc (-(B b+1)) (B b+1)} :=
    fun b j => abs_le.mp ((price _ _ _).trans (add_le_add le_rfl (d _ (by omega))))
  obtain ⟨z,_,φ,strict,u⟩ := C.tendsto_subseq (x:=fun n => x (n+N)) k
  let f := fun n => φ n + N
  have m : StrictMono f := fun _ _ g => Nat.add_lt_add_right (strict g) _
  have r (b j) : Tendsto (fun n => x (f n) b j) atTop (𝓝 (z b j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u b) j
  refine ⟨z,f,m,r,fun b j => ?_⟩
  have w := tendsto_const_nhds (x:=B b) |>.add (h.comp m.tendsto_atTop)
  rw [add_zero] at w
  exact le_of_tendsto_of_tendsto (r b j).abs w (Eventually.of_forall fun n => price _ _ _)

lemma partial_limit {x : ℕ → Array3} {y : Array3}
    (t : ∀ b j, Tendsto (fun n => x n b j) atTop (𝓝 (y b j))) (b : ℕ) :
    Tendsto (fun n => subtotal (x n) b) atTop (𝓝 (subtotal y b)) :=
  tendsto_finsetSum _ (fun j _ => tendsto_finsetSum _ (fun k _ => t k j))

#print axioms selection
#print axioms partial_limit
end Profile
end YMCS.Torus.ParityClover.Grid
end
