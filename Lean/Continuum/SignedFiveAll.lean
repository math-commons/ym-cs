import SignedFiveNeighbor
/-! The phase and probability estimates on arbitrary physical meshes, with no parity condition. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {w : Mesh 1 → ℕ} {ε : ℝ}
def UnitAt (w : Mesh 1 → ℕ) (k : ℤ) (ε : ℝ) (o : Mesh 1) :=
  ∀ F : Field o.sides → ℂ, Box (w o) F → ‖expectation (beta 1 o.a) k F‖ ≤ 1 + ε

lemma pull_self (F : Field N → ℂ) : pullBox F (M := N) = F := by
  funext U
  simp only [pullBox,unpack_input]

lemma unit_after_even (k : ℤ) (h : L ∈ sizes) (a : narrow L w) (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      UnitAt w k ε (stretch o 1) := by
  have j := next_narrow a
  filter_upwards [local_compare k h j (one_tiny L) (half_pos e),all_fit h j,
    complex_unit k h j (half_pos e)] with o t b c y F f
  have v := t y _ F f
  rw [pull_self] at v
  have g := c y _ (f.pull b)
  change ‖expectation (beta 1 o.a) k F‖ ≤ _
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add v g).trans_eq (by ring))

theorem all_complex (k : ℤ) (h : L ∈ sizes) (a : narrow L w) (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, UnitAt w k ε o := by
  filter_upwards [complex_unit k h a e,(prev_tends h).eventually (unit_after_even k h a e)]
    with o u v
  by_cases b : Even (o.sides 2).val
  · exact u b
  obtain ⟨m,q⟩ := (Nat.even_or_odd (o.sides 2).val).resolve_left b
  have f := o.counts 2
  have g : 2 < (o.sides 2).val := by omega
  have z := prev_time o g
  have t := v ⟨m,by omega⟩
  rwa [after_prev o g] at t

theorem all_variation (k : ℤ) (h : L ∈ sizes) (a : narrow L w) (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) [Fintype ι] (f : ι → Field o.sides → ℂ), Measurement (w o) f →
        ∑ j, ‖expectation (beta 1 o.a) k (f j)‖ ≤ 1 + ε := by
  filter_upwards [all_complex k h a e] with o t I _ f b
  rw [← b.align_norm]
  exact t _ (b.combine_box (fun _ => align_bound _))

/-- A single mesh threshold for every finite measurement supported in the patch. -/
theorem all_probability (k : ℤ) (h : L ∈ sizes) (a : narrow L w) (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) [Fintype ι] (f : ι → Field o.sides → ℂ), Measurement (w o) f →
        ∃ p : ι → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
          ∑ j, ‖expectation (beta 1 o.a) k (f j) - (p j : ℂ)‖ ≤
            Real.sqrt ((1+ε)*(2*ε)) + ε := by
  filter_upwards [all_variation k h a e] with o q I _ f b
  exact approximate _ (b.normal (beta_pos o).le k) (q I f b)

end YMCS.Marked.Shell.LocalPhase
end
