import LoopTimeMixedSite
/-!
# Site pairing as a link pairing after a one-step offset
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

namespace Local

def offset (s : ℤ) (x : Local) : Local where
  source := x.source
  sites w j i := x.sites w j i + if i = 2 then s else 0
  tracks := by
    intro j i
    have d := (x.tracks j i).add (BoxControl.shrinks.mul_const ((if i = 2 then s else 0 : ℤ):ℝ))
    simpa only [Int.cast_add,mul_add,zero_mul,add_zero] using d

lemma offset_fn (l : ℕ) (s : ℤ) (x : Local) (i : Index) :
    (x.offset s).fn l i = (fun U => x.fn l i (shiftBy (s:Stamp (Bath.volume i)) U)) := by
  funext U
  unfold fn entry shiftBy
  apply prod_congr rfl
  intro j _
  have h : lattice (Bath.volume i) (x.offset s).sites i.2 j =
      Rigid.addr (Plane.join 0 (s)) (lattice (Bath.volume i) x.sites i.2 j) := by
    change _ = lattice (Bath.volume i) x.sites i.2 j + Plane.join 0 (s)
    funext k
    fin_cases k <;> simp [lattice,offset,Plane.join]
    · rfl
    · rfl
    · exact Int.cast_add _ _
  rw [Q,Q,Y_slide,h]
  rfl


end Local

def rank (i : Index) := Classical.choose ((cube_even i.2 i.1) 2)
lemma period (i : Index) : (Bath.volume i 2).val = endIndex (rank i) + 1 :=
  Classical.choose_spec ((cube_even i.2 i.1) 2)

def site (l : ℕ) (i : Index) (F G : SiteField i → ℂ) :=
  expectation (beta 1 i.2.a) (l:ℤ)
    (fun U => conj (F ((origin (period i)).mirror U)) * G U)

lemma site_left (l : ℕ) (i : Index) (F G : SiteField i → ℂ) :
    site l i F G = finite l i (fun U => F (shiftBy (-1) U)) G := by
  refine congrArg (expectation (beta 1 i.2.a) (l:ℤ)) (funext fun U => ?_)
  rw [mirror_link,mul_comm]

lemma site_right (l : ℕ) (i : Index) {F G : SiteField i → ℂ} (h : Continuous F) (k : Continuous G) :
    site l i F G = finite l i F (fun U => G (shiftBy (-1) U)) := by
  rw [site_left]
  exact plane_symmetry _ _ h k _

lemma site_clover (l : ℕ) (i : Index) (x y : Local) :
    site l i (x.fn l i) (y.fn l i) = finite l i ((x.offset (-1)).fn l i) (y.fn l i) := by
  rw [site_left,Local.offset_fn,Int.cast_neg,Int.cast_one]

lemma site_read (C : Family) (l : ℕ) (i : Index) (x y : History) :
    site l i (read (C i) (stamped C i x)) (read (C i) (stamped C i y)) =
    Time.pair (beta 1 i.2.a) l (C i) (stamped C i x) (stamped C i y) := by
  simp only [site,pair_eq,read_reverse,read_real]

lemma site_cross (C : Family) (l : ℕ) (i : Index) (x : Local) (y : History) :
    site l i (x.fn l i) (read (C i) (stamped C i y)) =
    finite l i (x.fn l i) (staged C i y (-1)) := by
  rw [site_right l i (x.cont _ _) (read_cont _ _)]
  refine congrArg (finite l i (x.fn l i)) (funext fun U => ?_)
  simp only [staged,read_move,Int.cast_neg,Int.cast_one]

end Mixed

#print axioms Mixed.Local.offset
#print axioms Mixed.Local.offset_fn
#print axioms Mixed.period
#print axioms Mixed.site_left
#print axioms Mixed.site_right
#print axioms Mixed.site_clover
#print axioms Mixed.site_read
#print axioms Mixed.site_cross

end YMCS.Torus.WilsonLoop.Time
