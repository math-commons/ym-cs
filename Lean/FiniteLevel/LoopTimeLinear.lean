import LoopTimeSaw
/-!
# Product testing for a complex weight on the YM–CS regulator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

abbrev Weight (N : Shape) := C(Field N,ℂ)

def mean (β : ℝ) (k : ℤ) : Weight N →ₗ[ℂ] ℂ where
  toFun f := expectation β k f
  map_add' f g := (plus_mean _ _ f.continuous g.continuous).symm
  map_smul' c f := Half.factor_out β k f c

def data (L : List (Layer N 2)) : Weight N := ⟨Layer.eval L,Layer.continuous L⟩

def scalar (A : Layer N 2) : Weight N := ⟨A.fn,A.cont⟩

lemma data_cons (A : Layer N 2) (L : List (Layer N 2)) :
    data (A::L) = scalar A * data L := rfl

def increment (A B : Layer N 2) (L : List (Layer N 2)) : Weight N :=
  (scalar A - scalar B)^2 * data L

def Controlled (β : ℝ) (k : ℤ) (R : ℝ) (q : Weight N) :=
  ∀ L : List (Layer N 2), ‖mean β k (data L * q)‖ ≤ R

variable {R S : ℝ} {u v : Weight N}

lemma controlled_one (a : EvenBox N) (β : ℝ) (k : ℤ) :
    Controlled β k 1 (1 : Weight N) := by
  intro L
  rw [mul_one]
  exact Layer.expectation_bound a _ _ _

lemma Controlled.neg (h : Controlled β k R u) : Controlled β k R (-u) := by
  intro L
  rw [mul_neg,map_neg,norm_neg]
  exact h L

lemma Controlled.sub (h : Controlled β k R u) (g : Controlled β k S v) :
    Controlled β k (R+S) (u-v) := by
  intro L
  rw [mul_sub,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h L) (g L))

lemma Controlled.square (h : Controlled β k R u) (A B : Layer N 2) (L : List (Layer N 2)) :
    ‖mean β k (increment A B L * u)‖ ≤ 4*R := by
  have e : increment A B L * u =
      (data (A::A::L)*u - data (A::B::L)*u) +
      (data (B::B::L)*u - data (A::B::L)*u) := by
    simp only [increment,data_cons]
    ring
  rw [e,map_add,map_sub,map_sub]
  refine (norm_add_le _ _).trans ?_
  have d (X Y : List (Layer N 2)) :
      ‖mean β k (data X*u) - mean β k (data Y*u)‖ ≤ R+R :=
    (norm_sub_le _ _).trans (add_le_add (h X) (h Y))
  exact (add_le_add (d _ _) (d _ _)).trans_eq (by ring)

def lift (A : Layer N 2) (f : ℝ → ℝ) (p : Continuous f) (b : ∀ x, |f x| ≤ 1) :
    Layer N 2 where
  atSite := A.atSite
  fn U := (f (A.fn U).re : ℂ)
  cont := Complex.continuous_ofReal.comp (p.comp (Complex.continuous_re.comp A.cont))
  bound U := by rw [Complex.norm_real,Real.norm_eq_abs]; exact b _
  depends U V h := by rw [A.depends U V h]

def window (d : ℝ) (b : Bool) (A : Layer N 2) : Layer N 2 :=
  lift A (gate d b) (gate_cont d b) (gate_bound d b)

def readout (d : ℝ) (b : Bool) (A : Layer N 2) : Layer N 2 :=
  lift A (chart d b) (chart_cont d b) fun _ => saw_bound _

end Ribbon

#print axioms Ribbon.data_cons
#print axioms Ribbon.controlled_one
#print axioms Ribbon.Controlled.neg
#print axioms Ribbon.Controlled.sub
#print axioms Ribbon.Controlled.square

end YMCS.Torus.WilsonLoop.Time
