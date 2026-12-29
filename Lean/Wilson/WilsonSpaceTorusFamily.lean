import WilsonSpaceTorusMoving
/-!
# After extraction the thermal reconstruction accommodates any countable test family
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)


def subs (L : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (i n : ℕ) := L i (P n)

def changeTests (R : Responses) (P : ℕ → ℕ) (v : ℕ → Window) (p q : ℕ) :=
  R (P p) (P q) (v p) (v q)

include u

theorem TorusLimit.labels (P : ℕ → ℕ) :
    TorusLimit N b k (subs L P) θ (fun p q => R (P p) (P q)) :=
  ⟨fun p => u.tests (P p),fun p q => u.limit (P p) (P q)⟩

theorem TorusLimit.family (P : ℕ → ℕ) (v : ℕ → Window)
    (h : ∀ p, Tracks N (fun i => F i p) (v p)) :
    Palette N b k (subs L P) F θ ∧ Records N b k (subs L P) F (changeTests R P v) :=
  ⟨⟨(u.labels P).tests,fun p => (h p).1⟩,fun p q _ w _ a =>
    (u.labels P).moving p q (h p) (h q) w a⟩

theorem TorusLimit.restrict (P : ℕ → ℕ) (v : ℕ → Window) :
    Palette N b k (subs L P) (fun i p => sample (N i) (v p)) θ ∧
    Records N b k (subs L P) (fun i p => sample (N i) (v p)) (changeTests R P v) :=
  u.family P v (fun _ => Tracks.exact tendsto_const_nhds)

theorem TorusLimit.continuous (p q : ℕ) (f g : Window) :
    ContinuousOn (R p q f g) (Set.Ioo 0 1) := by
  let P (n : ℕ) := if n = 0 then p else q
  let v (n : ℕ) := if n = 0 then f else g
  obtain ⟨a,j⟩ := u.restrict P v
  simpa only [changeTests,P,v,if_pos rfl,if_neg one_ne_zero] using j.continuous a 0 1

#print axioms TorusLimit.labels
#print axioms TorusLimit.family
#print axioms TorusLimit.restrict
#print axioms TorusLimit.continuous
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
