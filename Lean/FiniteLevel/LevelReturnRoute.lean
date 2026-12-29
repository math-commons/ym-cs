import LevelReturnStep
/-!
# The full scalar contour comparison from two tests on the actual recorded laws
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

structure Funding (g : Grid D θ K₀ l.val) (a s r σ : ℝ) (d b₀ : ℕ) (z q v : ℝ) : Prop where
  ready : Ready g (s/2) σ
  pos : 0 < σ
  fast : 4*(l.val:ℝ)^d ≤ speed g σ
  repair : Repairs g.scheme l K₀ b₀ z q v (8*σ) a r
  pay : Patch.Pays g.scheme l K₀ b₀ z q v (8*σ) r

def Removals (a r : ℝ) (b₀ K₀ : ℕ) (z q v : ℝ) (n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → Removal a r b₀ K₀ z q v (X i)

def Phases (P : Plan l 1) (a h s δ p w r σ : ℝ) (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → PhaseTest P a h s δ p w r d i (X i) (X (i+1)) (clockAt l d σ X (i+1)/2)

def ActualRoute (l : ℕ+) (s h σ : ℝ) (d n : ℕ) (X : ℕ → Record) :=
  Contour.Route (account s σ d X) n d ((l.val:ℝ)^d) (clockAt l d σ X)
    (profile h d X) 1 0 (1/4^d)

theorem Recorded.route (c : Choice P a h s δ p w r d m)
    (fund : Funding g a s r σ d b₀ z q v) (sz : faces R ≤ 648)
    {J : Laws (site g.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site g.scheme R j) (betaAt g.scheme j) K₀ J X)
    (rep : Removals a r b₀ K₀ z q v n X) (ph : Phases P a h s δ p w r σ d n X) :
    ActualRoute l s h σ d n X := by
  have last : AtMesh g.scheme R j (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have hl : 2 ≤ l.val := g.dil
  have time := f.2.2.timing hl fund.pos fund.fast last
  have u := (f.support c fund.ready sz).1
  refine ⟨c.profile f.2.2 u.1,c.delay,fun _ _ => rfl,fun i _ => (profile_one h d i X).symm,
    fun i _ => integral_nonneg fun _ => norm_nonneg _,?_,?_,
    one_le_pow₀ (by exact_mod_cast l.prop),time.large,time.cool,time.back,u.initial d l⟩
  · intro i _
    refine ⟨(exp_pos _).le,?_⟩
    change exp (-(8*σ*(X i).coupling)) ≤ _
    rw [mul_assoc (-8:ℝ),reset]
    exact le_of_eq (congrArg Real.exp (by ring))
  intro i hi
  exact (f.2.2 i hi).analyzed fund.pay sz rfl rfl
    (f.2.2.mesh (S:=g.scheme) rfl last hi) (rep i hi) (ph i hi)

theorem ActualRoute.absolute (f : ActualRoute l s h σ d n X) :
    ‖(X 0).law.trace - capTrace s (X n)‖ ≤
      capMass s (X n) / exp (4*(σ*(X n).coupling)) := by
  have t := (Contour.Route.chain f).absolute
  rw [mul_assoc,reset] at t
  exact t

#print axioms Recorded.route
#print axioms ActualRoute.absolute

end YMCS.Level.PureGuard
