import MobileBands
import ObservedTheorem

/-!
# Uniform control of the terminal observed clovers

The current grid can stay fixed while the bare spacing goes to zero.
Take the mean under the law on that grid after the actual integrations.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

variable {R : α → ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → observedLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {l : ℕ+} {τ a B F V : ℝ} {p : Label} {I : Laws N}


def ProbeBound (I : Laws N) (D : ℝ) :=
  ∀ f : Field N → ℂ, ∀ C : ℝ, 0 ≤ C → (∀ U, ‖f U‖ ≤ C) → ‖I.normalizedProbe f‖ ≤ C*D

lemma probe_value (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (F : ℝ)
    {D : ℝ} (d : ∀ U, ‖observedValue l τ k n N F U‖ ≤ D) :
    ProbeBound (observedLaw l τ k n F N) D := by
  intro f C c v
  have e : (observedLaw l τ k n F N).normalizedProbe f =
      ∫ U, f U * observedValue l τ k n N F U ∂prior N := by
    rw [Laws.normalizedProbe,Laws.probe,← integral_div]
    apply integral_congr_ae
    filter_upwards with U
    unfold observedValue
    rw [div_eq_mul_inv,mul_assoc,mul_comm ((observedLaw l τ k n F N).a U)]
  rw [e]
  refine le_trans (norm_integral_le_of_norm_le_const (C := C*D) (ae_of_all _ (fun U => ?_))) ?_
  · rw [norm_mul]
    exact mul_le_mul (v U) (d U) (norm_nonneg _) c
  · simp

lemma terminal_window (l : ℕ+) (N : Shape) (v : 0 < V) :
    ∀ᶠ B : ℝ in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      F ∈ ObservationWindow ((B*l.val)⁻¹) V N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Forest.count N*l.val/V)] with B t z F h
  have q : 0 < B := zero_lt_one.trans_le t
  have e : 0 < B*(l.val:ℝ) := by positivity
  have j : 1 ≤ B*(l.val:ℝ) := one_le_mul_of_one_le_of_one_le t
    (by exact_mod_cast (show 1 ≤ l.val from l.pos))
  have u := q.trans_le h.1
  refine ⟨u,fun i => ?_,?_⟩
  · rw [← div_eq_inv_mul]
    exact ((div_le_one e).mpr h.2).trans (by exact_mod_cast (N i).pos)
  · rw [windowFraction,min_eq_right (inv_le_one_of_one_le₀ j),mul_assoc,← div_eq_inv_mul,
      ← mul_div_assoc,le_div_iff₀ e]
    have b := (div_le_iff₀ v).mp z
    have m : B^2 ≤ F^3 :=
      (pow_le_pow_left₀ q.le h.1 2).trans (pow_le_pow_right₀ (t.trans h.1) (by decide))
    linarith only [mul_le_mul_of_nonneg_right b q.le,mul_le_mul_of_nonneg_left m v.le]

lemma terminal_probe (g : ObservedTheory l τ k V) (v : 0 < V) (N : Shape) :
    ∀ᶠ B : ℝ in atTop, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      ProbeBound (observedLaw l τ k n F N) D := by
  filter_upwards [terminal_window l N v,eventually_gt_atTop (0:ℝ)] with B w t
  let K := Set.Icc B (B*l.val) ×ˢ (Set.univ : Set (Field N))
  obtain ⟨_,s,c,_⟩ := g ((B*l.val)⁻¹) (by positivity) N
  have u : K ⊆ ObservationDomain ((B*l.val)⁻¹) V N := fun x b => w _ b.1
  obtain ⟨C,d⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (c.mono u)
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp s 1 one_pos] with n y F f
  apply probe_value
  intro U
  have m : (F,U) ∈ K := ⟨f,Set.mem_univ _⟩
  have b := y (F,U) (u m)
  rw [dist_comm,dist_eq_norm] at b
  exact (norm_le_norm_sub_add _ (limitValue l τ k N F U)).trans
    (by linarith only [b,d _ m,le_abs_self C])

def rootSite (N : Shape) : Site N := fun j => ↑((N j).val/8)

def cloverReading (p : Label) (I : Laws N) :=
  I.normalizedProbe fun U => ∏ v : Vertex,
    (baseY (site (rootSite N) v) p U - I.normalizedProbe (baseY (site (rootSite N) v) p))

lemma clover_bound (N : Shape) (p : Label) (D : ℝ) (d : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Laws N, ProbeBound I D → ‖cloverReading p I‖ ≤ C := by
  let f := fun v => baseY (site (rootSite N) v) p
  have e (v : Vertex) : ∃ b, ∀ U, ‖f v U‖ ≤ b := by
    have t : Continuous (f v) := Y_continuous ..
    obtain ⟨b,h⟩ := isCompact_univ.exists_bound_of_continuousOn t.continuousOn
    exact ⟨b,fun U => h U (Set.mem_univ _)⟩
  choose b y using e
  have g (v : Vertex) : 0 ≤ b v := (norm_nonneg _).trans (y v 1)
  let T := ∏ v, (b v+b v*D)
  have t : 0 ≤ T := prod_nonneg fun v _ => add_nonneg (g v) (mul_nonneg (g v) d)
  refine ⟨T*D,mul_nonneg t d,?_⟩
  intro I w
  apply w _ T t
  intro U
  rw [norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro v _
  exact (norm_sub_le _ _).trans (add_le_add (y v U) (w _ _ (g v) (y v)))

def grid (l : ℕ+) (j : ℕ) : Shape := fun _ => sideCount (tiles l j+1)
def cloverPrice (F : ℝ) := 4^8*(F/4)^32

/-- At a fixed original depth n, keep j steps of resolution above the
22-cube and carry out n-j unrestricted integrations. -/
def readingAt (l : ℕ+) (τ : ℝ) (k : ℤ) (p : Label) (F : ℝ) (n j : ℕ) :=
  let G := F*l.val^j
  (cloverPrice G : ℂ) * cloverReading p (observedLaw l τ k (n-j) G (grid l j))

lemma initial_probe (F : ℝ) (k : ℤ) (f : Field N → ℂ) :
    (Laws.start N F k).normalizedProbe f = expectation F k f := by
  rw [Laws.normalizedProbe,Laws.probe,Laws.trace,expectation]
  apply congrArg (fun z : ℂ => z / Z N F k)
  exact integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)

lemma clover_bare (k : ℤ) (p : Label) (o : Mesh 1) :
    cloverReading p (Laws.start o.sides (beta 1 o.a) k) = bare k p o := by
  simp only [cloverReading,initial_probe]
  rfl

lemma last_reading (l : ℕ+) (τ : ℝ) (k : ℤ) (p : Label) (n : ℕ)
    (h : 0 < F) (s : (meshFor (bareSpacing l n F)).a = bareSpacing l n F) :
    readingAt l τ k p F n n = test k p (towerCube l n F) := by
  let o := towerCube l n F
  have t : o.a = bareSpacing l n F := s
  have y : beta 1 o.a = F*l.val^n := by
    rw [t,beta,bareSpacing,mul_one]
    field_simp
  have d : cloverReading p (Laws.start (grid l n) (F*l.val^n) k) = bare k p o := by
    rw [← y]
    exact clover_bare k p o
  simp only [readingAt,Nat.sub_self,observedLaw]
  rw [d,bare_eq,← mul_assoc,← Complex.ofReal_mul]
  have v : cloverPrice (F*l.val^n) * (o.a^32/4^8) = 1 := by
    rw [t,bareSpacing,cloverPrice]
    field_simp
  rw [v,Complex.ofReal_one,one_mul]

theorem first_reading (g : ObservedTheory l τ k V) (v : 0 < V) (p : Label) :
    ∀ᶠ B : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      ‖readingAt l τ k p F n 0‖ ≤ C := by
  filter_upwards [terminal_probe g v (grid l 0),eventually_gt_atTop (0:ℝ)] with B e b
  obtain ⟨D,d,x⟩ := e
  obtain ⟨A,w,y⟩ := clover_bound (grid l 0) p D d
  refine ⟨cloverPrice (B*l.val)*A,?_⟩
  filter_upwards [x] with n h F f
  simp only [readingAt,Nat.sub_zero,pow_zero,mul_one,norm_mul,Complex.norm_real]
  have z := b.trans_le f.1
  have r : 0 ≤ cloverPrice F := by unfold cloverPrice; positivity
  rw [Real.norm_of_nonneg r]
  apply mul_le_mul _ (y _ (h F f)) (norm_nonneg _) (by unfold cloverPrice; positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right f.2 (by norm_num)) _) (by positivity)

#print axioms probe_value
#print axioms terminal_window
#print axioms terminal_probe
#print axioms clover_bound
#print axioms initial_probe
#print axioms clover_bare
#print axioms last_reading
#print axioms first_reading

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
