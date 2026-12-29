import ReadSignal

/-!
# Four separated clover products measured on one physical cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}

def octet (l : ℕ) (P : Plan m) (n : ℕ) :=
  let T : Finset Vertex := univ
  let E := (Fintype.equivFin (T × Fin m)).symm
  Torus.Continuum.correlation one_pos (l:ℤ) one_pos
    (fun j => P.labels (E j).2) (stencil P (periods n n n) (index E))

lemma octet_limit (l : ℕ) (h : Valid P) (q : Room P n) :
    Tendsto (observation l P n n n univ) BoxControl.fine (𝓝 (octet l P n)) := by
  let T : Finset Vertex := univ
  let E := (Fintype.equivFin (T × Fin m)).symm
  have i : Function.Injective (index E) := fun _ _ e =>
    E.injective (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd Vertex (Fin m)) e))
  have v : Tendsto (rectangle (arm q.1) (arm q.1) (arm q.1)) BoxControl.fine
      (approach thermalNode (periods n n n)) :=
    rect_limit _ _ _ BoxControl.shrinks
  have a := inside h q q q
  have t := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos
    (fun j => P.labels (E j).2)).2 _ (stencil_ok a i)).2.comp
    (positions_limit a v (fun _ => rfl) (index E))
  exact t.congr fun w => (enumerate w l P.labels (nodes (dim3 w n n n) w P) E).symm

def Sized (l : ℕ) (P : Plan m) (n : ℕ) (H : ℝ) :=
  Room P n ∧ 0 ≤ H ∧ ‖octet l P n‖ < H^8

theorem Sized.bound (f : Replicas.Profile l Z₀) (h : Valid P) (s : Scalar l r)
    (u : Start Z₀ d n J ε) (v : Sized l P n H) :
    dist (plane l P) (view l P n n n) ≤ charge J*H*ε :=
  estimate f h s u v.1 v.2.1
    (((octet_limit l h v.1).norm.eventually (gt_mem_nhds v.2.2)).mono fun _ e => e.le)

def Signal (l n : ℕ) (J ε : ℝ) :=
  ∃ (x : StateWord) (H K : ℝ), let A := placedPair x x
    let B := placedPair (advance x 1) x
    Sized l A n H ∧ Sized l B n K ∧
      charge J*(H+K)*ε < dist (view l A n n n) (view l B n n n)

theorem Signal.survives (f : Replicas.Profile l Z₀) (s : Scalar l r)
    (u : Start Z₀ d n J ε) (v : Signal l n J ε) : Survives l := by
  obtain ⟨x,H,K,h,k,b⟩ := v
  refine (tests s).mpr ⟨x,fun e => ?_⟩
  have c := h.bound f (validPair ..) s u
  have m := k.bound f (validPair ..) s u
  rw [dist_comm,e] at c
  exact b.not_ge ((dist_triangle _ _ _).trans ((add_le_add c m).trans_eq (by ring)))

#print axioms octet_limit
#print axioms Sized.bound
#print axioms Signal.survives

end YMCS.Marked.InfiniteBox.FiniteRead
