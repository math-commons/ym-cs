import LoopTimeChainResult
/-!
# Site positivity on general rectangular thermal boxes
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle

structure Box where
  shape : Shape
  mesh : Mesh 1
  half : ℕ
  split : XJ.Cut shape half
  even : EvenBox shape

abbrev half (i : Box) := i.half
lemma split (i : Box) : XJ.Cut i.shape i.half := i.split
def finite (l : ℕ) (i : Box) (f g : Field i.shape → ℂ) :=
  XJ.innerRP (beta 1 i.mesh.a) l g f

def rank (i : Box) := Classical.choose ((i.even) 2)
lemma period (i : Box) : (i.shape 2).val = endIndex (rank i) + 1 :=
  Classical.choose_spec ((i.even) 2)

def site (l : ℕ) (i : Box) (F G : Field i.shape → ℂ) :=
  expectation (beta 1 i.mesh.a) (l:ℤ)
    (fun U => conj (F ((origin (period i)).mirror U)) * G U)

lemma site_left (l : ℕ) (i : Box) (F G : Field i.shape → ℂ) :
    site l i F G = finite l i (fun U => F (shiftBy (-1) U)) G := by
  refine congrArg (expectation (beta 1 i.mesh.a) (l:ℤ)) (funext fun U => ?_)
  rw [mirror_link,mul_comm]

lemma site_right (l : ℕ) (i : Box) {F G : Field i.shape → ℂ} (h : Continuous F) (k : Continuous G) :
    site l i F G = finite l i F (fun U => G (shiftBy (-1) U)) := by
  rw [site_left]
  exact plane_symmetry _ _ h k _


variable {ι : Type} [Fintype ι]
variable {i : Box} (h : 1 ≤ beta 1 i.mesh.a)
variable (F : ι → Field i.shape → ℂ) (q : ∀ j, XJ.Early (split i) (F j))

include h q in
theorem site_positive :
    LinkRP.formPositive (fun x y => site l i (F y) (F x)) := by
  simpa only [Complex.ofReal_one,one_mul,site] using
    weighted (l:=l) (period i) (i.even) h F (fun j => (q j).1)
      (fun j => early_near _ _ (q j)) (u:=fun _ => 1) continuous_const
      (fun _ _ _ => rfl) (fun _ => zero_le_one)

def attach (i : Box) (v : Spatial (i.shape)) (f : Field i.shape → ℂ) :=
  fun U => (insertion v 0).fn U * f U

lemma site_minus (l : ℕ) (v : Spatial (i.shape)) {f g : Field i.shape → ℂ}
    (p : Continuous f) (r : Continuous g) :
    site l i f g - site l i (attach i v f) (attach i v g) =
      expectation (beta 1 i.mesh.a) (l:ℤ)
        (fun U => defect v U * (conj (f ((origin (period i)).mirror U)) * g U)) := by
  have c {f g : Field i.shape → ℂ} (p : Continuous f) (r : Continuous g) :
      Continuous (fun U => conj (f ((origin (period i)).mirror U)) * g U) :=
    (Complex.continuous_conj.comp (p.comp (origin _).mirror_cont)).mul r
  unfold site
  rw [minus_mean _ _ (c p r) (c (f:=attach i v f) (g:=attach i v g) ((insertion v 0).cont.mul p) ((insertion v 0).cont.mul r))]
  refine congrArg (expectation _ _) (funext fun U => ?_)
  simp only [attach,defect,mirrored_value,neg_zero,map_mul,insertion_real,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.mul_conj']
  ring

include h q in
theorem site_contract (v : Spatial (i.shape)) :
    LinkRP.formPositive (fun x y =>
      site l i (F y) (F x) - site l i (attach i v (F y)) (attach i v (F x))) := by
  simp_rw [fun x y => site_minus l v (q x).1 (q y).1]
  exact weighted (period i) (i.even) h F (fun j => (q j).1)
    (fun j => early_near _ _ (q j)) (defect_cont _) (defect_boundary _ _) (defect_nonnegative _)


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.split
#print axioms Mixed.Rectangle.period
#print axioms Mixed.Rectangle.site_left
#print axioms Mixed.Rectangle.site_right
#print axioms Mixed.Rectangle.site_positive
#print axioms Mixed.Rectangle.site_minus
#print axioms Mixed.Rectangle.site_contract

end YMCS.Torus.WilsonLoop.Time
