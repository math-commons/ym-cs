import CloverCycle

/-! Reduce all six one-point tests at every placement to the first diagonal
entry at the origin, on varying rectangles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree
namespace Cyclic

def permuteMesh (r : Mesh R) : Mesh R :=
  ⟨r.a,r.pos,r.sides ∘ cyc,fun i => r.counts (cyc i),r.ref,r.ref_count,r.nearest⟩

def oneDiag (k : ℤ) (i : Axis) (r : Mesh 1) :=
  single r.a (beta 1 r.a) k r.ref (diag i) (0 : Site r.sides)

def AtOrigin (k : ℤ) (i : Axis) :=
  ∀ L ∈ sizes, ∃ z, Tendsto (oneDiag k i) (approach thermalNode L) (𝓝 z)

lemma cycle_one (k : ℤ) (i : Axis) (r : Mesh 1) :
    oneDiag k i (permuteMesh r) = oneDiag k (cyc i) r := by
  exact congrArg₂ (fun a b : ℂ => (a-b)/(r.a:ℂ)^3)
    (diag_cycle (N := r.sides) (beta 1 r.a) k i)
    (center_cycle (beta 1 r.a) k r.ref i)

lemma next_test {i : Axis} (h : AtOrigin k i) : AtOrigin k (cyc i) := by
  intro L a
  obtain ⟨z,q⟩ := h (L ∘ cyc) (fun j => a (cyc j))
  have t : Tendsto thermalNode (approach (thermalNode (R := 1)) L) (𝓝 (0,L)) := tendsto_comap
  have e : Tendsto (permuteMesh (R := 1)) (approach thermalNode L)
      (approach thermalNode (L ∘ cyc)) := by
    apply tendsto_comap_iff.mpr
    exact t.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp t.snd_nhds (cyc j))
  exact ⟨z,(q.comp e).congr (cycle_one k i)⟩

lemma all_diag (h : AtOrigin k 0) (i : Axis) : AtOrigin k i := by
  have a := next_test h
  rw [show cyc 0 = 1 by decide] at a
  have b := next_test a
  rw [show cyc 1 = 2 by decide] at b
  fin_cases i
  · exact h
  · exact a
  exact b

lemma diag_converges (h : AtOrigin k 0) (p : Fin n → Label) (j : Fin n) :
    Settles (fun o => diffRead k p o j) := by
  intro X a
  by_cases eq : (p j).val.1=(p j).val.2
  · let i := (p j).val.1
    have r : p j = diag i := Subtype.ext (Prod.ext rfl eq.symm)
    obtain ⟨z,q⟩ := all_diag h i X.1 a.1
    have v : Tendsto fieldNode (approach (fieldNode (R := 1)) X) (𝓝 (0,X)) := tendsto_comap
    have m : Tendsto Observation.grid (approach (fieldNode (R := 1)) X)
        (approach thermalNode X.1) :=
      tendsto_comap_iff.mpr (v.fst_nhds.prodMk_nhds v.snd_nhds.fst_nhds)
    refine ⟨z,(q.comp m).congr fun o => ?_⟩
    rw [diff_origin,r]
    rfl
  refine ⟨0,tendsto_const_nhds.congr fun o => ?_⟩
  exact (Half.off_single _ _ _ _ _ _ eq).symm

def atZero (r : Mesh 1) : Observation 1 1 := ⟨r,fun _ => 0,fun _ _ => 0⟩

set_option maxHeartbeats 700000 in
theorem difference_iff (k : ℤ) : Differences k ↔ AtOrigin k 0 := by
  refine ⟨?_,fun a _ p j => diag_converges a p j⟩
  intro d L a
  let X : Samples 1 := (L, fun _ _ => 0)
  have u : X ∈ separated 1 := ⟨a,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨z,q⟩ := d 1 (fun _ => diag 0) 0 X u
  have t : Tendsto thermalNode (approach (thermalNode (R := 1)) L) (𝓝 (0,L)) := tendsto_comap
  have e : Tendsto atZero (approach thermalNode L) (approach fieldNode X) := by
    apply tendsto_comap_iff.mpr
    refine t.fst_nhds.prodMk_nhds (t.snd_nhds.prodMk_nhds ?_)
    exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ =>
      tendsto_const_nhds.congr fun r => by simp [atZero]
  refine ⟨z,(q.comp e).congr fun r => ?_⟩
  simp only [Function.comp_apply,diffRead,atZero,oneDiag]

theorem first_criterion (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      AtOrigin k 0 ∧ ∀ n (p : Fin n → Label), Settles (localRead k p) := by
  rw [intrinsic_criterion k hg hR,difference_iff]

end Cyclic

end YMCS.Marked
end
