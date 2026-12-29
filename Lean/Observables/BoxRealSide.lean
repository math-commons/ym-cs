import BoxWordSequence

/-!
# Attaching a slab of arbitrary positive physical width to an integer box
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
abbrev Beam := Shell.Unpaired.Arm (id : Mesh 1 → Mesh 1) BoxControl.fine
variable {A B D : Beam} {u v M : ℝ}

def extra (u : ℝ) (w : Mesh 1) := LengthChange.cut u w.a
def tag (n : ℕ) (u : ℝ) (w : Mesh 1) := cut w n + 1 + extra u w
def outer (n : ℕ) (u : ℝ) (w : Mesh 1) := tag n u w + 1 + extra u w

def slots (f : Mesh 1 → ℕ) (w : Mesh 1) := LengthChange.side (f w) (f w)

lemma joined (f g : Mesh 1 → ℕ)
    (a : Stress.tracks Mesh.a BoxControl.fine (slots f) u)
    (b : Stress.tracks Mesh.a BoxControl.fine (slots g) v) :
    Stress.tracks Mesh.a BoxControl.fine (slots (fun w => f w + 1 + g w)) (u+v) := by
  unfold Stress.tracks at *
  refine (a.add b).congr fun w => ?_
  simp only [slots,LengthChange.side,Nat.cast_add,Nat.cast_one]
  ring

lemma extra_limit (p : 0 < u) : Stress.tracks Mesh.a BoxControl.fine (slots (extra u)) u :=
  (LengthChange.regular (D:=id) BoxControl.shrinks p).reaches

lemma tag_limit (h : 0 < n) (p : 0 < u) :
    Stress.tracks Mesh.a BoxControl.fine (slots (tag n u)) (length n+u) :=
  joined (fun w => cut w n) (extra u) (BoxControl.count_limit h) (extra_limit p)

lemma outer_limit (h : 0 < n) (p : 0 < u) :
    Stress.tracks Mesh.a BoxControl.fine (slots (outer n u)) (length n+u+u) :=
  joined (tag n u) (extra u) (tag_limit h p) (extra_limit p)

def longer (h : 0 < n) (p : 0 < u) : Beam :=
  ⟨slots (tag n u),fun w => by unfold slots LengthChange.side;omega,
    length n+u,add_pos (BoxControl.positive h) p,tag_limit h p⟩

lemma outer_eq (n : ℕ) (u : ℝ) (w : Mesh 1) :
    slots (tag n u) w = LengthChange.side (cut w n) (outer n u w) := by
  unfold slots outer tag LengthChange.side;omega

def price (l : ℕ) (A B : Beam) (n : ℕ) (u : ℝ) (w : Mesh 1) :=
  LengthChange.price (beta 1 w.a) l (A.len w) (B.len w) (cut w n) (outer n u w)

def tollAt (l : ℕ) (A B : Beam) (n : ℕ) (u : ℝ) (w : Mesh 1) :=
  Padding.factor (beta 1 w.a) l (A.len w) (B.len w) (cut w n) (extra u w) (tag n u w)

theorem limit_price (f : Replicas.Profile l Z₀) (A B : Beam) (h : 0 < n) (p : 0 < u) :
    Tendsto (price l A B n u) BoxControl.fine
      (𝓝 (LengthChange.factor Z₀ A.size B.size (length n) (length n+u+u))) :=
  LengthChange.factor_limit (D:=id) (R:=fun w => cut w n) (V:=outer n u)
    f BoxControl.shrinks A.pos B.pos (BoxControl.positive h)
    (add_pos (add_pos (BoxControl.positive h) p) p) A.reaches B.reaches
    (BoxControl.count_limit h) (outer_limit h p)


def weight (Z₀ : Period → ℝ) (A B : Beam) (n : ℕ) (u : ℝ) :=
  exp (Stress.rect Z₀ (length n) A.size B.size + Stress.rect Z₀ u A.size B.size -
    Stress.rect Z₀ (length n+u) A.size B.size)

lemma weight_eq (Z₀ : Period → ℝ) (A B : Beam) (n : ℕ) (u z : ℝ) :
    weight Z₀ A B n u =
      LimitRank.Z (Stress.rect Z₀) z (length n) A.size B.size *
      LimitRank.Z (Stress.rect Z₀) z u A.size B.size /
      LimitRank.Z (Stress.rect Z₀) z (length n+u) A.size B.size := by
  rw [weight,LimitRank.Z,LimitRank.Z,LimitRank.Z,← exp_add,← exp_sub]
  simp only [LimitRank.excess]
  congr 1
  ring

theorem limit_toll (f : Replicas.Profile l Z₀) (A B : Beam) (h : 0 < n) (p : 0 < u) :
    Tendsto (tollAt l A B n u) BoxControl.fine (𝓝 (weight Z₀ A B n u)) := by
  have t := Stress.panel_limit (Q:=id) (M:=A.len) (J:=B.len)
    f BoxControl.shrinks A.pos B.pos A.reaches B.reaches
  have y := ((t _ (BoxControl.positive h) _ (BoxControl.count_limit h)).add
    (t _ p _ (extra_limit p))).sub (t _ (add_pos (BoxControl.positive h) p) _ (tag_limit h p))
  refine y.rexp.congr fun w => ?_
  change exp (Stress.panel w l (full w n) (A.len w) (B.len w) +
    Stress.panel w l (slots (extra u) w) (A.len w) (B.len w) -
    Stress.panel w l (slots (tag n u) w) (A.len w) (B.len w)) = _
  unfold BoxControl.full slots
  rw [log_equation _ _ _ _ (show tag n u w = cut w n + 1 + extra u w from rfl),
    exp_sub,exp_add,exp_log (mass_pos (held w) _ _ _ _),exp_log (mass_pos (held w) _ _ _ _),
    exp_log (mass_pos (held w) _ _ _ _)]
  rfl

#print axioms joined
#print axioms extra_limit
#print axioms tag_limit
#print axioms outer_limit
#print axioms outer_eq
#print axioms limit_price
#print axioms weight_eq
#print axioms limit_toll

end YMCS.Marked.InfiniteBox
