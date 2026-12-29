import CrossPolarTest

/-!
# A reflected pair from disjoint stretches of one line

Use the even ticks on one side of the cut and the odd ticks on the
other side. Every pair is a translate of an admissible reflected pair.
Discrete convexity places the half-period value below every term.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {N : Shape} {o : Mesh 1} {q l : ℕ} {p : Label} {k : ℤ} {β : ℝ}

/-- The diagonal and mixed entries used in the polar test have positive
time reflection sign. -/
lemma ProbeLabel.sign (b : ProbeLabel p) : parity 2 p = 1 := by
  rcases b with rfl|rfl <;> simp [parity,Cyclic.diag,mixed01]

def evenMark (k : ℤ) (o : Mesh 1) (b : ProbeLabel p) : Mark o.sides where
  field x := localQ o.a (beta 1 o.a) k p x
  cont _ := ((Y_continuous ..).sub continuous_const).div_const _
  shift x v U := (q_move o v k p x U).symm
  reflect x U := by rw [local_mirror,b.sign,one_mul]
  early e x m := by
    have f := early_center (beta 1 o.a) k
      ((LeafTest.curvature o.a (beta 1 o.a) p).supported e m)
    change Early _ ((LeafTest.curvature o.a (beta 1 o.a) p).centered _ _ _) at f
    rwa [LeafTest.curvature_eq] at f

lemma clock_flip (N : Shape) (s : ℤ) :
    reflectSite (clockStep N s) = clockStep N (-s-1) := by
  funext j
  by_cases h : j = 2
  · subst j
    simp [time_read,clockStep]
  rw [reflected_space _ h]
  simp [clockStep,h]

def evenTick (l : ℕ) (i : Fin l) : ℤ := 2*((l:ℤ) + i.val)
def oddTick (l : ℕ) (j : Fin l) : ℤ := -2*(j.val:ℤ)-1
def reflectionTick (i j : Fin l) : ℤ := (l:ℤ) + i.val + j.val

lemma cross_line_eq (A : Mark N) (β : ℝ) (k : ℤ) (i j : Fin l) :
    (pairRead β k (A.field (clockStep N (evenTick l i)))
      (A.field (clockStep N (oddTick l j)))).re =
    A.timeSquare β k (reflectionTick i j) := by
  let z := (l:ℤ)+i.val-j.val
  rw [Mark.timeSquare,A.pair_at β k _ (clockStep N z),clock_flip,← clock_add,← clock_add]
  rw [show reflectionTick i j + z = evenTick l i by unfold reflectionTick evenTick z; omega,
    show -reflectionTick i j - 1 + z = oddTick l j by unfold reflectionTick oddTick z; omega]

lemma line_cut (b : PairBox q o) : Cut o.sides (2*middle o) := by
  have := b.2
  unfold Cut middle
  omega

lemma line_center (A : Mark o.sides) (b : PairBox q o) (a : 0 ≤ β)
    (k : ℤ) (w : 3 ≤ l) (r : 4*l ≤ middle o) (i j : Fin l) :
    A.column β k (pole o) ≤ A.timeSquare β k (reflectionTick i j) := by
  let d := reflectionTick i j
  have h : 3 ≤ d ∧ d ≤ (middle o:ℤ) := by unfold d reflectionTick; omega
  have f := (A.bend (line_cut b) a k).edges (u:=d) (v:=(middle o:ℤ))
    (d:=((2*middle o:ℕ):ℤ)-d) (by omega) (by omega) (by omega) (by omega)
  rw [← A.ends (line_cut b) β k] at f
  have y : pole o 2 = clockStep o.sides (middle o) 2 := by
    rw [clockStep,Pi.single_eq_same,Int.cast_natCast]
    rfl
  rw [A.coincide β k y]
  exact f.elim id id

theorem line_pair_lower (k : ℤ) (t : ProbeLabel p) (b : PairBox q o)
    (w : 3 ≤ l) (r : 4*l ≤ middle o) (i j : Fin l) :
    ‖pairValue k p o‖ ≤
      (pairRead (beta 1 o.a) k
        (localQ o.a (beta 1 o.a) k p (clockStep o.sides (evenTick l i)))
        (localQ o.a (beta 1 o.a) k p (clockStep o.sides (oddTick l j)))).re := by
  let A := evenMark k o t
  have h := line_center A b (beta_pos o).le k w r i j
  rw [← cross_line_eq,Mark.column] at h
  have m : innerRP (beta 1 o.a) k (A.field (pole o)) (A.field (pole o)) =
      (‖pairValue k p o‖:ℂ) := (diameter_inner k p o).trans (signed_pair k p b)
  rw [m,Complex.ofReal_re] at h
  exact h

def lineMean (k : ℤ) (o : Mesh 1) (p : Label) (s : Fin l → ℤ) (U : Field o.sides) :=
  (l:ℂ)⁻¹ * ∑ i, localQ o.a (beta 1 o.a) k p (clockStep o.sides (s i)) U

def lineCross (k : ℤ) (p : Label) (o : Mesh 1) (l : ℕ) :=
  (pairRead (beta 1 o.a) k
    (lineMean k o p (evenTick l)) (lineMean k o p (oddTick l))).re

lemma pair_of_means (β : ℝ) (k : ℤ) {F G : Fin l → Field N → ℂ}
    (f : ∀ i, Continuous (F i)) (g : ∀ i, Continuous (G i)) :
    pairRead β k (fun U => (l:ℂ)⁻¹ * ∑ i, F i U) (fun U => (l:ℂ)⁻¹ * ∑ i, G i U) =
    ((l:ℂ)⁻¹ * (l:ℂ)⁻¹) * ∑ i, ∑ j, pairRead β k (F i) (G j) := by
  have c (i j) : Continuous (fun U => F i U * G j U) := (f i).mul (g j)
  have d (i) : Continuous (fun U => ∑ j, F i U * G j U) :=
    continuous_finsetSum _ fun j _ => c i j
  have e (U) : (∑ i, F i U)*(∑ j, G j U) = ∑ i, ∑ j, F i U * G j U := by
    rw [sum_mul]
    simp only [mul_sum]
  simp only [pairRead,mul_mul_mul_comm (l:ℂ)⁻¹ _ (l:ℂ)⁻¹,e,
    expect_factor,← sum_mean β k _ d,← sum_mean β k _ (c _)]

lemma line_expansion (k : ℤ) (o : Mesh 1) (p : Label) (l : ℕ) :
    lineCross k p o l = ((l:ℝ)⁻¹ * (l:ℝ)⁻¹) * ∑ i, ∑ j,
      (pairRead (beta 1 o.a) k
        (localQ o.a (beta 1 o.a) k p (clockStep o.sides (evenTick l i)))
        (localQ o.a (beta 1 o.a) k p (clockStep o.sides (oddTick l j)))).re := by
  have c (x : Site o.sides) : Continuous (localQ o.a (beta 1 o.a) k p x) :=
    ((Y_continuous ..).sub continuous_const).div_const _
  unfold lineCross lineMean
  rw [pair_of_means (F:=fun i => localQ o.a (beta 1 o.a) k p (clockStep o.sides (evenTick l i)))
    (G:=fun j => localQ o.a (beta 1 o.a) k p (clockStep o.sides (oddTick l j)))
    _ _ (fun i => c _) (fun j => c _)]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.re_sum]

theorem line_lower (k : ℤ) (t : ProbeLabel p) (b : PairBox q o)
    (w : 3 ≤ l) (r : 4*l ≤ middle o) :
    ‖pairValue k p o‖ ≤ lineCross k p o l := by
  rw [line_expansion]
  have h : (l:ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  calc
    _ = (l:ℝ)⁻¹ * (l:ℝ)⁻¹ * ∑ _i : Fin l, ∑ _j : Fin l, ‖pairValue k p o‖ := by
      rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => sum_le_sum fun j _ => line_pair_lower k t b w r i j)
      (by positivity)

def lineLength (o : Mesh 1) := middle o / 4

lemma line_fits (b : PairBox q o) (a : o.a ≤ 1/(q:ℝ)/8) :
    3 ≤ lineLength o ∧ 4*lineLength o ≤ middle o := by
  have m : 8 ≤ ⌊(1/(q:ℝ))/o.a⌋₊ := by
    have z := o.pos
    rw [Nat.le_floor_iff (by positivity)]
    rw [le_div_iff₀ o.pos]
    norm_num
    rw [one_div] at a
    linarith
  unfold lineLength middle
  have := b.2
  omega

end YMCS.Marked.XJ.Match.Cross.Gram.Board
