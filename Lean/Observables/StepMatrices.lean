import StepKernel

/-!
# A linear equation for the successive weighted rows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

open YMCS.Torus.Prediction
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation
variable {v : AngleSlot M → ℝ} {A : ℝ → AngleSlot M → ℝ}


def Coefficients.single (u : Sensor M) (c : ℝ) : Coefficients M :=
  ⟨1,fun _ => u,fun _ => c⟩

lemma Coefficients.single_read (p : Setup l τ k) (u : Sensor M) (c : ℝ) (U : Field M) :
    (Coefficients.single u c).read p U = c • u.read p U := by
  simp [single,read,Complex.real_smul]

abbrev Columns (l : ℕ+) (N : Shape) :=
  ∀ i, AngleSlot (subGrid l N i) → AngleSlot (subGrid l N (i+1)) → ℝ

def ResponseAt (p : Setup l τ k) (B : Moves l N) (L : Columns l N) (d : ℕ) :=
  ∀ i < d, ∀ j, HasDerivAt
    (fun t : ℝ => B i (expPoint p.t (t • Ward.Scalar.basis j))) (L i j) 0

abbrev FamilyRows (l : ℕ+) (N : Shape) := ∀ i, Coefficients (subGrid l N i)

def familyRead (p : Setup l τ k) (Z : FamilyRows l N) : Reports l N :=
  fun i => (Z i).read p

structure TransportMatrix (p : Setup l τ k) (L : Columns l N) (m : ℕ)
    (vac : Prop) (C : ℝ) (n : ℕ) (u : Sensor (subGrid l N n))
    (z : RootsAt l N) (Z : FamilyRows l N) : Prop where
  anchor : z n = u.base
  parents : ∀ i < n, z i = priorSite l N i (z (i+1))
  bound : ∀ i ≤ n, (Z i).size p (z i) ≤ C * ((l.val:ℝ)^i)^m
  closed : vac → ∀ i ≤ n, (Z i).closed
  terminal : Z n = Coefficients.single u (((l.val:ℝ)^n)^m)
  linear : ∀ i < n, ∀ j,
    (Z (i+1)).symbol p (L i j) = (Z i).symbol p (Ward.Scalar.basis j)

variable {L : Columns l N} {o : Sensor (subGrid l N n)} {Z : FamilyRows l N}

lemma TransportMatrix.slopes (w : TransportMatrix p L m vac C n o z Z)
    (s : SingleChart p.t) (e : Steps p V B q d) (r : ResponseAt p B L d)
    (h : n ≤ d) (a : i < n) :
    TestSlope p (increment p B (familyRead p Z) i) := by
  intro j
  have t := a.trans_le h
  have v : B i (expPoint p.t ((0:ℝ) • Ward.Scalar.basis j)) = 0 := by
    rw [zero_smul,Continuation.exp_zero,(e.step i t).unit]
  have x := (Z (i+1)).jet s v (r i t j)
  have y := (Z i).jet s (by simp) (ray_at (Ward.Scalar.basis j))
  have b := x.sub y
  rw [w.linear i a j,sub_self] at b
  exact b

lemma unitFee_pos (p : Setup l τ k) : 0 < unitFee p :=
  zero_lt_one.trans_le (le_max_left ..)

theorem TransportMatrix.test (w : TransportMatrix p L m vac C n o z Z)
    (s : SingleChart p.t) (g : Narrow l p.t) (e : Steps p V B q d) (r : ResponseAt p B L d)
    (h : n ≤ d) :
    rowTest p B m vac (C*unitFee p) n o.base (o.read p) := by
  refine ⟨z,familyRead p Z,⟨w.anchor,w.parents,?_,fun i _ => (Z i).vanish s,
    fun a i b => Coefficients.flat p (w.closed a i b),fun _ a => w.slopes s e r h a⟩,?_⟩
  · intro i a
    apply ((Z i).bound s g (z i)).enlarge
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (w.bound i a) (unitFee_pos p).le
  intro U _
  rw [familyRead,w.terminal,Coefficients.single_read]

def Reaches (p : Setup l τ k) (L : Columns l N) (m : ℕ)
    (vac : Prop) (C : ℝ) (n : ℕ) (u : Sensor (subGrid l N n)) :=
  ∃ z Z, TransportMatrix p L m vac C n u z Z

structure MatrixTests (p : Setup l τ k) (L : Columns l N) (C : ℝ) (d : ℕ) : Prop where
  nonneg : 0 ≤ C
  link : ∀ n ≤ d, ∀ x i a, Reaches p L 1 False C n (.link x i a)
  face : ∀ n ≤ d, ∀ x i j a, Reaches p L 2 True C n (.face x i j a)
  delta : ∀ x i j a b u, Reaches p L 3 True C d (.delta x i j a b u)

theorem MatrixTests.targets (w : MatrixTests p L C d)
    (s : SingleChart p.t) (g : Narrow l p.t) (e : Steps p V B q d) (r : ResponseAt p B L d) :
    Targets p B (C*unitFee p) d := by
  refine ⟨mul_nonneg w.nonneg (unitFee_pos p).le,?_,?_,?_⟩
  · intro n h a x i
    obtain ⟨_,_,m⟩ := w.link n h x i a
    exact m.test s g e r h
  · intro n h a x i j
    obtain ⟨_,_,m⟩ := w.face n h x i j a
    exact m.test s g e r h
  intro i j a b x u
  obtain ⟨_,_,m⟩ := w.delta x i j a b u
  exact m.test s g e r le_rfl

#print axioms Coefficients.single_read
#print axioms TransportMatrix.slopes
#print axioms unitFee_pos
#print axioms TransportMatrix.test
#print axioms MatrixTests.targets

end YMCS.Marked.XJ.Match.Compatible.LocalLift
