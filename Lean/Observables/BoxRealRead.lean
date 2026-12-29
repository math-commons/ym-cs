import BoxRealPrice

/-!
# Finite products on boxes with independently chosen lengths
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
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)

def box (A B D : Beam) (w : Mesh 1) := dim (D.len w) (A.len w) (B.len w)

def read (l : ℕ) (P : Plan m) (A B D : Beam) (w : Mesh 1) :=
  avg w l P.labels (nodes (box A B D w) w P) {base}

def Holds (l : ℕ) (P : Plan m) (A B D : Beam) (H : ℝ) :=
  ∀ᶠ w in BoxControl.fine, Cap w l P.labels (nodes (box A B D w) w P) H

lemma cycle_box (A B D : Beam) (w : Mesh 1) :
    box B D A w = (box A B D w) ∘ cyc := by
  funext i;fin_cases i <;> rfl

lemma cycle_read (l : ℕ) (P : Plan m) (A B D : Beam) (w : Mesh 1) :
    read l (spin P) B D A w = read l P A B D w := by
  unfold read
  rw [cycle_box]
  have t := rotate_avg w l P.labels (nodes (box A B D w) w P) {base}
  rw [image_singleton,show Board.turn base = base from rfl] at t
  exact t

lemma Holds.cycle (g : Holds l P A B D H) : Holds l (spin P) B D A H := by
  filter_upwards [g] with w h
  intro T
  obtain ⟨R,rfl⟩ := (Finite.injective_iff_surjective.mp
    (show Function.Injective (image Board.turn : Finset Vertex → Finset Vertex) from
      image_injective turn_inj)) T
  rw [cycle_box]
  exact (congrArg norm (rotate_avg w l P.labels (nodes (box A B D w) w P) R)).le.trans (h R)

lemma read_limit (l : ℕ) (h : Inside P (rect_size D A B)) :
    Tendsto (read l P A B D) BoxControl.fine (𝓝 (physical l P (rect_size D A B))) := by
  let F := fun j : Fin m => (base,j)
  have i : Function.Injective F := fun _ _ e => congrArg Prod.snd e
  have v := rect_limit D A B BoxControl.shrinks
  have t := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos P.labels).2 _
    (stencil_ok h i)).2.comp (positions_limit h v (fun _ => rfl) F)
  refine t.congr fun w => ?_
  unfold read
  rw [base_eq]
  have e (j) : Board.site (nodes (box A B D w) w P j) base = nodes (box A B D w) w P j := by
    funext i;simp [Board.site,base]
  exact congrArg (Torus.moment w.a (beta 1 w.a) l w.ref P.labels) (funext e)

lemma Safe.long (h : Safe P n w) (q : 0 < n) (p : 0 < u) (A B : Beam) (j : Fin m) :
    (nodes (box A B (longer q p) w) w P j 2).val = Shell.blocks (P.pos j 2) w := by
  apply ZMod.val_natCast_of_lt
  change _ < (rect (A.len w) (B.len w) (tag n u w) (tag n u w) 2).val
  rw [LengthChange.count]
  have := h j 2
  unfold tag
  omega

#print axioms cycle_box
#print axioms cycle_read
#print axioms Holds.cycle
#print axioms read_limit
#print axioms Safe.long

end YMCS.Marked.InfiniteBox
