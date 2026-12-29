import TwinSplit
/-!
# Paired gauge weights on the two sides of a common reflection
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

variable (D : Factor) (c : Cut N) (β : ℝ)

def full (s : Pattern N) (A : Both N) : ℂ :=
  ((Torus.gauge β A.1 * Torus.gauge β A.2 * all D s A : ℝ) : ℂ)

def piece (s : Pattern N) (B U : Both N) : ℂ :=
  ((c.halfWeight true (boltzmann β) (fun _ => true) B.1 U.1 *
    c.halfWeight true (boltzmann β) (fun _ => true) B.2 U.2 * interior D c s U : ℝ) : ℂ)

def seam (B : Both N) : ℝ := c.seamWeight β B.1 * c.seamWeight β B.2

lemma full_cont (s : Pattern N) : Continuous (full D β s) :=
  Complex.continuous_ofReal.comp ((((gauge_continuous β).comp continuous_fst).mul
    ((gauge_continuous β).comp continuous_snd)).mul (all_cont D s))

lemma piece_cont (s : Pattern N) (B : Both N) : Continuous (piece D c β s B) :=
  Complex.continuous_ofReal.comp (((((c.half_cont true (bcont β) _ B.1)).comp
    continuous_fst).mul ((c.half_cont true (bcont β) _ B.2).comp continuous_snd)).mul
      (inside_cont D c s))

lemma boundary_bound (s : Pattern N) (B : Both N) :
    ‖((seam c β B * wall D c s B : ℝ) : ℂ)‖ ≤ seam c β B := by
  have u (W) : 0 ≤ c.seamWeight β W :=
    c.boundary_nn true (a:=boltzmann β) (fun _ => (Real.exp_pos _).le) _ _
  have p : 0 ≤ seam c β B := mul_nonneg (u _) (u _)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg p]
  exact mul_le_of_le_one_right p (on_wall _ _ _ _)

lemma local_split (s : Pattern N) (B U V : Both N) :
    full D β s (splice c B U V) = ((seam c β B * wall D c s B : ℝ) : ℂ) *
      (piece D c β s B U * conj (piece D c β (s ∘ c.reflectMark false) B V)) := by
  rw [full,split_all]
  simp only [splice,WilsonLoop.Time.gauge_split, piece,seam, Complex.conj_ofReal,Complex.ofReal_mul,map_mul]
  ring

lemma reflected_split (s : Pattern N) (B U V : Both N) :
    full D β (c.copy false true s) (splice c B U V) = (seam c β B:ℂ) *
      (piece D c β s B U * conj (piece D c β s B V)) := by
  rw [full,duplicate]
  simp only [splice,WilsonLoop.Time.gauge_split,piece,seam, Complex.conj_ofReal,Complex.ofReal_mul,map_mul]
  ring

#print axioms local_split
#print axioms reflected_split

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
