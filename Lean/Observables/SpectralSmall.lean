import SpectralBoxes

/-!
# Exact centered small-period criterion for the YM-CS continuum limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1} {u v : ℝ}

open Cross Cross.Gram Cross.Gram.Board


lemma LocalBox.cube_cap {l : Label}
    (a : LocalBox k (fun _ : Fin (Fintype.card Vertex) => l) b b b)
    (p : 0 < ρ) (m : 4*ρ < b) : Capped (𝓝[>] (0:ℝ)) (test k l ∘ smallCube ρ) := by
  let L : Period := fun _ => 4*ρ
  have h : L ∈ sizes := fun _ => by positivity
  let e := (Fintype.equivFin Vertex).symm
  have z := vertices_clear (d:=fun _ => 1/8) h e (fun _ => by norm_num)
  obtain ⟨c,v⟩ := a _ z m m m
  have w := Cross.Gram.Board.cube_limit p
  have u := vertices_limit (d:=fun _ => 1/8) h e (fun x => endpoint (smallCube ρ x))
    w (endpoint_limit h w)
  have r := (v.comp u).norm
  refine ⟨‖c‖+1,?_⟩
  filter_upwards [r.eventually (gt_mem_nhds (lt_add_one _))] with i q
  rw [Function.comp_apply,Board.test,full_read k l _ _ e]
  exact q.le

/-- The upper period can depend on the order and labels. No mean differences
between boxes, no comparison to a second cutoff and no extra norm bound enter. -/
def SmallCentered (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∃ b, 0 < b ∧ LocalBox k P b b b

theorem SmallCentered.control (a : SmallCentered k) : SliceControl k := by
  have h : 2 ≤ Fintype.card Vertex := by rw [vertex_count]; decide
  obtain ⟨u,p,d⟩ := a _ h (fun _ => Cyclic.diag 0)
  obtain ⟨v,q,e⟩ := a _ h (fun _ => mixed01)
  apply (bounds_iff_control _).mp
  apply bounds_of_cubes
  have m : Tendsto (fun x : ℝ => 4*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 4
  apply Eventually.frequently
  filter_upwards [m.eventually (gt_mem_nhds p),m.eventually (gt_mem_nhds q),
    self_mem_nhdsWithin] with ρ y z r
  exact ⟨d.cube_cap r y,e.cube_cap r z⟩

theorem small_centered_iff (k : ℤ) : SmallCentered k ↔ SeparatedProducts k := by
  constructor
  · intro a n l P
    obtain ⟨b,p,q⟩ := a n l (backLabel ∘ (backLabel ∘ (backLabel ∘ P)))
    exact single_box a.control (by omega) q p p p
  intro a n l P
  exact ⟨1,one_pos,fun X h _ _ _ => a n l P X h⟩

theorem centered_small_construction {g R : ℝ} (k : ℤ) (p : 0 < g) (q : 0 < R) :
    FixedTorusLimit g k R ↔ SmallCentered k.natAbs := by
  rw [small_centered_iff,Orbit.centered_criterion k p q]

#print axioms LocalBox.cube_cap
#print axioms SmallCentered.control
#print axioms small_centered_iff
#print axioms centered_small_construction

end YMCS.Marked.XJ.Match.GapContinuation
