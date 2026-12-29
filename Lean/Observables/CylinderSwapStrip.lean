import CylinderTheory

/-!
# Swap two time slabs without growing the transverse mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

def strip (S : Base) (w : Mesh 1) (c : ℕ) :=
  rect ((spatial S.px).len w) ((spatial S.py).len w) (cut w c) (cut w c)

def toll (S : Base) (l c d : ℕ) (w : Mesh 1) :=
  Padding.factor (beta 1 w.a) l ((spatial S.px).len w) ((spatial S.py).len w)
    (cut w c) (cut w (d-c)) (cut w d)

lemma strip_margin (S : Base) (q : 0 < c) (v : c ≤ a) (j : Fin m) (x : 0 < P.pos j 2)
    (y : P.pos j 2 < (c:ℝ)/3) :
    ∀ᶠ w in BoxControl.fine,
      margin (cut w c) 2 (lattice (strip S w c) (round P) w j) ∧
      Together (lattice (strip S w c) (round P) w j) (lattice (strip S w a) (round P) w j) := by
  have u := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (c:ℝ)
  have h := round_tracks P j 2
  have d := h.add (BoxControl.shrinks.mul_const 3)
  rw [zero_mul,add_zero] at d
  filter_upwards [h.eventually (lt_mem_nhds x),d.eventually_lt u (by linarith),
    margin_time (P:=P) q j x y] with w z b g
  let k := round P w j 2
  change 0 < w.a * (k:ℝ) at z
  change w.a * (k:ℝ) + w.a * 3 < w.a * (unit w:ℝ) * c at b
  have i : 0 < k := by exact_mod_cast pos_of_mul_pos_right z w.pos.le
  rw [← mul_add,mul_assoc] at b
  have f : k + 3 < (unit w:ℤ)*c := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  refine ⟨g,rfl,rfl,?_⟩
  have read (r : ℕ) (e : c ≤ r) :
      ((lattice (strip S w r) (round P) w j 2).val : ℤ) = k := by
    have eq : ((strip S w r) 2).val = 2 * (unit w * r) :=
      BoxControl.full_eq w (q.trans_le e)
    have m := Nat.mul_le_mul_left (unit w) e
    have o : k + 3 < (↑(unit w * c) : ℤ) := by exact_mod_cast f
    rw [lattice,ZMod.val_intCast]
    exact Int.emod_eq_of_lt i.le (by omega)
  exact_mod_cast (read c le_rfl).trans (read a v).symm

def fee (S : Base) (l a c d : ℕ) (w : Mesh 1) :=
  4 * toll S l c (c+c) w * toll S l d a w *
    |LengthChange.price (beta 1 w.a) l ((spatial S.px).len w) ((spatial S.py).len w) (cut w c) (cut w d)|

lemma jump_mesh (S : Base) (l : ℕ) (q : 0 < c) (v : 0 < d) (e : a = c+c+d)
    (p : Upper P) (h : ∀ j, P.pos j 2 < (c:ℝ)/3) :
    ∀ᶠ w in BoxControl.fine,
      jump w l P (lattice (strip S w a) (shifted P c) w)
        (lattice (strip S w a) (shifted P d) w) ≤ fee S l a c d w *
        |pairing w l P (lattice (strip S w c) (round P) w)
          (lattice (strip S w c) (round P) w)| := by
  filter_upwards [eventually_all.mpr (fun j => strip_margin (P:=P) S q
    (by omega : c ≤ a) j (p.2 j) (h j))] with w z
  have y := cut_sum w q (show c < c+c by omega)
  have u := cut_sum w v (show d < a by omega)
  rw [show c+c-c = c by omega] at y
  rw [show a-d = c+c by omega] at u
  have j : cut w a = cut w c + 1 + (cut w c + 1 + cut w d) := by omega
  rw [shifted_lattice,shifted_lattice,fee,toll,toll,
    show c+c-c = c by omega,show a-d = c+c by omega]
  exact jump_cost j (fun i => (z i).2) (fun i => (z i).1) w l (cut w (c+c)) P

#print axioms strip_margin
#print axioms jump_mesh

end YMCS.Marked.InfiniteBox.Cylinder
