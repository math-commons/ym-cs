import LoopStability
/-!
# Complex site reflection positivity with a free nonnegative boundary insertion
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

variable (c : Cut N)

lemma diagonal_positive (B : Field N) (k : ℤ) {f : Field N → ℂ} (h : Continuous f) :
    0 ≤ c.sesqui B k f f := by
  obtain ⟨J,u,p,q,t⟩ := c.expansion B k
  have e : c.sesqui B k f f =
      dot (fun i => vectorEntry (prior N) (p i) f) (fun i => vectorEntry (prior N) (p i) f) := by
    unfold Cut.sesqui
    simp only at t
    simp_rw [t]
    exact average_entries _ _ q h h
  rw [e,dot_diagonal,Complex.nonneg_iff]
  exact ⟨sum_nonneg fun _ _ => sq_nonneg _, rfl⟩

def NearSide (f : Field N → ℂ) : Prop :=
  ∀ B U V, f (c.paste B U V) = f (c.paste B U U)

def Boundary (b : Field N → ℝ) : Prop :=
  ∀ B U V, b (c.paste B U V) = b B

lemma gauge_split (β : ℝ) (B U V : Field N) :
    Torus.gauge β (c.paste B U V) = c.seamWeight β B *
      (c.halfWeight true (boltzmann β) (fun _ => true) B U *
       c.halfWeight true (boltzmann β) (fun _ => true) B V) := by
  rw [SiteCut.gauge_product,c.split_weight]
  rfl

lemma reflect_positive (β : ℝ) (k : ℤ) {f : Field N → ℂ} {b : Field N → ℝ}
    (h : Continuous f) (n : NearSide c f) (q : Continuous b) (s : Boundary c b)
    (a : ∀ U, 0 ≤ b U) :
    0 ≤ ∫ U, density β k U * (b U * (conj (f (c.mirror U)) * f U)) ∂prior N := by
  let F := fun U => (Torus.gauge β U:ℂ) * (b U * (conj (f (c.mirror U)) * f U))
  have e : (∫ U, density β k U * (b U * (conj (f (c.mirror U)) * f U)) ∂prior N) =
      integralC k F :=
    integral_congr_ae (Eventually.of_forall fun U => by unfold density F; ring)
  have hf : Continuous F :=
    (Complex.continuous_ofReal.comp (gauge_continuous β)).mul
      ((Complex.continuous_ofReal.comp q).mul
        ((Complex.continuous_conj.comp (h.comp c.mirror_cont)).mul h))
  rw [e,c.totalC k hf]
  apply integral_nonneg
  intro B
  let v := fun U => (c.halfWeight true (boltzmann β) (fun _ => true) B U:ℂ) *
    f (c.paste B U U)
  have hv : Continuous v := (Complex.continuous_ofReal.comp
    (c.half_cont true (bcont β) _ B)).mul (h.comp
      (c.paste_cont continuous_const continuous_id continuous_id))
  have ev (U V) : F (c.paste B U V) =
      (↑(c.seamWeight β B * b B)) * (v U * conj (v V)) := by
    unfold F v
    rw [c.paste_swap,n B U V,n B V U,s B U V,gauge_split]
    simp only [map_mul,Complex.ofReal_mul,Complex.conj_ofReal]
    ring
  change (0:ℂ) ≤ c.condC k F B
  rw [c.condC_eq k B ev]
  have t : 0 ≤ c.seamWeight β B :=
    c.boundary_nn true (a:=boltzmann β) (fun _ => (Real.exp_pos _).le) _ _
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨mul_nonneg t (a B),rfl⟩)
    (diagonal_positive c B k hv)

lemma reflection (d : EvenBox N) {β : ℝ} (p : 1 ≤ β) (l : ℕ)
    {f : Field N → ℂ} {b : Field N → ℝ}
    (h : Continuous f) (n : NearSide c f) (q : Continuous b) (s : Boundary c b)
    (a : ∀ U, 0 ≤ b U) :
    0 ≤ expectation β l (fun U => b U * (conj (f (c.mirror U)) * f U)) := by
  obtain ⟨_,e⟩ := even_time d
  rw [expectation,total_real e,div_eq_mul_inv,← Complex.ofReal_inv]
  exact mul_nonneg (reflect_positive c β l h n q s a)
    (Complex.nonneg_iff.mpr ⟨(inv_pos.mpr (total_pos e l β d p)).le,rfl⟩)

#print axioms diagonal_positive
#print axioms gauge_split
#print axioms reflect_positive
#print axioms reflection

end YMCS.Torus.WilsonLoop.Time
