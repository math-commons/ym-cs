import SignedFiveAll
/-! Uniform continuity for unscaled patches on all physical rectangles under a change in time length. -/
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


variable {w D : Mesh 1 → ℕ} {ε : ℝ}

lemma stretch_twice (q : Mesh 1) (j k : ℕ) :
    stretch (stretch q j) k = stretch q (j+k) := by
  refine mesh_eq rfl rfl fun d => ?_
  simp only [stretch_len]
  split <;> omega

def ChangeAt (w D : Mesh 1 → ℕ) (k : ℤ) (ε : ℝ) (q : Mesh 1) :=
  ∀ (N : Shape) (F : Field N → ℂ), Box (w q) F →
    ‖expectation (beta 1 q.a) k (pullBox F (M := (stretch q (D q)).sides)) -
      expectation (beta 1 q.a) k (pullBox F (M := q.sides))‖ ≤ ε

lemma jump_tiny (v : Tiny (approach thermalNode L) id D) :
    Tiny (approach thermalNode L) id (fun o => 1 + D (stretch o 1)) := by
  unfold Tiny at *
  have a := (spacing L).add (v.comp (stretch_limit tendsto_id (one_tiny L)))
  rw [zero_add] at a
  refine a.congr fun q => ?_
  simp only [id_eq,Function.comp_apply,stretch,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma compare_after_even (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ChangeAt w D k ε (stretch o 1) := by
  filter_upwards [local_compare k h (next_narrow a) (jump_tiny v) (half_pos e),
    local_compare k h (next_narrow a) (one_tiny L) (half_pos e)] with o t b y N F g
  rw [stretch_twice]
  have z := t y N F g
  have j := b y N F g
  rw [norm_sub_rev] at j
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add z j).trans_eq (add_halves ε))

theorem all_compare (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ChangeAt w D k ε o := by
  filter_upwards [local_compare k h a v e,
    (prev_tends h).eventually (compare_after_even k h a v e)] with o u t
  by_cases b : Even (o.sides 2).val
  · exact u b
  obtain ⟨m,q⟩ := (Nat.even_or_odd (o.sides 2).val).resolve_left b
  have f := o.counts 2
  have g : 2 < (o.sides 2).val := by omega
  have z := prev_time o g
  have j := t ⟨m,by omega⟩
  rwa [after_prev o g] at j

end YMCS.Marked.Shell.LocalPhase
end
