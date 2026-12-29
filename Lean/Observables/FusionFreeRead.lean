import FusionFreePhase

/-!
# Continuum readings on any fixed starting cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

variable {a b c d : Span}

def cube (c : Span) := rect_size c.beam c.beam c.beam

lemma cube_side (c : Span) : cube c = fun _ => c.size := by
  funext i; fin_cases i <;> rfl

def free_octet (l : ℕ) (P : Plan m) (c : Span) :=
  let T : Finset Vertex := univ
  let E := (Fintype.equivFin (T × Fin m)).symm
  Torus.Continuum.correlation one_pos (l:ℤ) one_pos
    (fun j => P.labels (E j).2) (stencil P (cube c) (index E))

lemma free_octet_limit (l : ℕ) (h : Valid P) (q : Fits P c) :
    Tendsto (free_observation l P c c c univ) BoxControl.fine (𝓝 (free_octet l P c)) := by
  let T : Finset Vertex := univ
  let E := (Fintype.equivFin (T × Fin m)).symm
  have i : Function.Injective (index E) := fun _ _ e =>
    E.injective (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd Vertex (Fin m)) e))
  have v : Tendsto (rectangle c.beam c.beam c.beam) BoxControl.fine
      (approach thermalNode (cube c)) :=
    rect_limit _ _ _ BoxControl.shrinks
  have a := q.inside h
  have t := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos
    (fun j => P.labels (E j).2)).2 _ (stencil_ok a i)).2.comp
    (positions_limit a v (fun _ => rfl) (index E))
  exact t.congr fun w => (enumerate w l P.labels (nodes (free_dim3 w c c c) w P) E).symm

lemma free_sharp_view (h : ∀ᶠ i in U, Valid (A i) ∧ Fits (A i) c) (D : ι → ℝ) (l : ℕ) :
    FreeSharp U l A c c c D {base} ↔
      Tendsto (fun i => D i * ‖physical l (A i) (cube c)‖) U (𝓝 1) := by
  refine successive ?_
  filter_upwards [h] with i v
  have q := v.2
  have e := read_limit (A:=c.beam) (B:=c.beam) (D:=c.beam) l (q.inside v.1)
  exact (e.norm.const_mul (D i)).congr (fun _ => by simp [free_reflected,free_reading]; exact Or.inl rfl)

lemma free_value_view (h : ∀ᶠ i in U, Valid (A i) ∧ Fits (A i) c) (D : ι → ℝ) (l : ℕ) (z : ℂ) :
    Tendsto (free_value l A c c c D) (U.curry BoxControl.fine) (𝓝 z) ↔
      Tendsto (fun i => (D i:ℂ) * physical l (A i) (cube c)) U (𝓝 z) := by
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  rw [tendsto_iff_dist_tendsto_zero]
  refine successive ?_
  filter_upwards [h] with i v
  have q := v.2
  have e := read_limit (A:=c.beam) (B:=c.beam) (D:=c.beam) l (q.inside v.1)
  exact (e.const_mul (D i:ℂ)).dist tendsto_const_nhds

#print axioms cube_side
#print axioms free_octet_limit
#print axioms free_sharp_view
#print axioms free_value_view

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
