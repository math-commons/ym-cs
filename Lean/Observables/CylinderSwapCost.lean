import CylinderSwapStrip

/-!
# The two normalization prices and the determinant ratio at fixed area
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

def bill (S : Base) (Z₀ : Period → ℝ) (c d : ℕ) :=
  exp (Stress.rect Z₀ (length c) S.x S.y + Stress.rect Z₀ (length (d-c)) S.x S.y -
    Stress.rect Z₀ (length d) S.x S.y)

def charge (S : Base) (Z₀ : Period → ℝ) (a c d : ℕ) :=
  4 * bill S Z₀ c (c+c) * bill S Z₀ d a *
    |LengthChange.factor Z₀ S.x S.y (length c) (length d)|

lemma toll_limit (S : Base) (f : Replicas.Profile l Z₀) (p : 0 < c) (q : c < d) :
    Tendsto (toll S l c d) BoxControl.fine (𝓝 (bill S Z₀ c d)) := by
  let A := spatial S.px
  let B := spatial S.py
  have h := Stress.panel_limit (Q:=id) (M:=A.len) (J:=B.len)
    f BoxControl.shrinks A.pos B.pos A.reaches B.reaches
  have v (j : ℕ) (u : 0 < j) := h _ (BoxControl.positive u) _ (BoxControl.count_limit u)
  refine (((v c p).add (v (d-c) (by omega))).sub (v d (by omega))).rexp.congr fun w => ?_
  unfold BoxControl.full
  rw [log_equation _ _ _ _ (cut_sum w p q),id_eq,exp_sub,exp_add,
    exp_log (mass_pos (held w) _ _ _ _),exp_log (mass_pos (held w) _ _ _ _),
    exp_log (mass_pos (held w) _ _ _ _)]
  rfl

theorem fee_limit (S : Base) (f : Replicas.Profile l Z₀) (q : 0 < c) (v : 0 < d)
    (e : a = c+c+d) : Tendsto (fee S l a c d) BoxControl.fine (𝓝 (charge S Z₀ a c d)) := by
  have u := toll_limit S f q (by omega : c < c+c)
  have z := toll_limit S f v (by omega : d < a)
  have j := LengthChange.factor_limit (D:=id) (R:=fun w => cut w c) (V:=fun w => cut w d)
    (A:=(spatial S.px).len) (B:=(spatial S.py).len) f BoxControl.shrinks S.px S.py
    (BoxControl.positive q) (BoxControl.positive v) (spatial S.px).reaches
    (spatial S.py).reaches (BoxControl.count_limit q) (BoxControl.count_limit v)
  exact (((u.const_mul 4).mul z).mul j.abs)

#print axioms toll_limit
#print axioms fee_limit

end YMCS.Marked.InfiniteBox.Cylinder
