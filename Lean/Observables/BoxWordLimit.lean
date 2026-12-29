import BoxWordArrive

/-!
# Canonical continuum values and the starting bound on a cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}

def physical (l : ℕ) (P : Plan m) (L : Period) :=
  Torus.Continuum.correlation one_pos (l:ℤ) one_pos P.labels
    (L,fun j i => P.pos j i / L i)

def view (l : ℕ) (P : Plan m) (a b c : ℕ) :=
  physical l P (periods a b c)

lemma view_limit (l : ℕ) (h : Inside P (periods a b c)) (A : 0 < a) (B : 0 < b) (D : 0 < c) :
    Tendsto (observation l P a b c {base}) BoxControl.fine (𝓝 (view l P a b c)) := by
  let F := fun j : Fin m => (base,j)
  have i : Function.Injective F := fun _ _ e => congrArg Prod.snd e
  have v : Tendsto (rectangle (arm D) (arm A) (arm B)) BoxControl.fine
      (approach thermalNode (periods a b c)) :=
    rect_limit _ _ _ BoxControl.shrinks
  have t := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos P.labels).2 _
    (stencil_ok h i)).2.comp (positions_limit h v (fun _ => rfl) F)
  refine t.congr fun w => ?_
  unfold observation
  rw [base_eq]
  have e (j) : Board.site (nodes (dim3 w a b c) w P j) base = nodes (dim3 w a b c) w P j := by
    funext i;simp [Board.site,base]
  exact congrArg (Torus.moment w.a (beta 1 w.a) l w.ref P.labels) (funext e)

def index (E : Fin n ≃ T × Fin m) (j : Fin n) : Vertex × Fin m :=
  ((E j).1.val,(E j).2)

lemma enumerate (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N)
    (E : Fin n ≃ T × Fin m) :
    avg w l p x T = Torus.moment w.a (beta 1 w.a) l w.ref (fun j => p (E j).2)
      (fun j => Board.site (x (E j).2) (E j).1.val) := by
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  let f := fun v j => Q w.a (beta 1 w.a) l w.ref (p j) (Board.site (x j) v) U
  have e := Equiv.prod_comp E (fun y => f y.1.val y.2)
  rw [Fintype.prod_prod_type] at e
  exact (prod_attach T (fun v => ∏ j, f v j)).symm.trans e.symm

lemma copy_limit (l : ℕ) (h : Inside P (periods a b c)) (A : 0 < a) (B : 0 < b) (D : 0 < c)
    (T : Finset Vertex) :
    ∃ z : ℂ, Tendsto (observation l P a b c T) BoxControl.fine (𝓝 z) := by
  let E := (Fintype.equivFin (T × Fin m)).symm
  have i : Function.Injective (index E) := fun _ _ e =>
    E.injective (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd Vertex (Fin m)) e))
  have v : Tendsto (rectangle (arm D) (arm A) (arm B)) BoxControl.fine
      (approach thermalNode (periods a b c)) :=
    rect_limit _ _ _ BoxControl.shrinks
  have t := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos
    (fun j => P.labels (E j).2)).2 _ (stencil_ok h i)).2.comp
    (positions_limit h v (fun _ => rfl) (index E))
  exact ⟨_,t.congr fun w => (enumerate w l P.labels (nodes (dim3 w a b c) w P) E).symm⟩


lemma seed (l : ℕ) (h : Valid P) (q : Room P n) : ∃ C : ℝ, 0 ≤ C ∧ Envelope l P n n n C := by
  choose z g using copy_limit l (inside h q q q) q.1 q.1 q.1
  let C := 1 + ∑ T, ‖z T‖
  refine ⟨C,by unfold C; positivity,?_⟩
  apply eventually_all.mpr
  intro T
  have t : ‖z T‖ < C :=
    lt_add_of_pos_of_le zero_lt_one (single_le_sum (f:=fun R => ‖z R‖)
      (fun _ _ => norm_nonneg _) (mem_univ T))
  exact ((g T).norm.eventually (gt_mem_nhds t)).mono fun _ e => le_of_lt e

#print axioms view_limit
#print axioms enumerate
#print axioms copy_limit
#print axioms seed

end YMCS.Marked.InfiniteBox
