import ParitySourceChoice
import ParityStartGeometry
/-!
# A first step for the actual unrestricted clover sample

This theorem produces the fields, exact signed law, separation and
size identities. It does not require a marked history as input.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

variable (S : LadderScheme l τ 1)

def decay := rateOut S.setup.s₂ - S.setup.s₂.r

lemma decay_pos (hl : 32 ≤ l.val) : 0 < decay S := by
  have h : (32:ℝ) ≤ l.val := by exact_mod_cast hl
  unfold decay rateOut
  nlinarith [S.setup.s₂.disk.data.pos]

def sampleAt {N : Shape} (a β d : ℝ) (m : ℕ+) (e : Fin 2 → Label) (q : Fin 2 → Site N) :
    Cluster.Sample :=
  ⟨N,Laws.start N β 1,fun U => ∏ i, Bare.field a β 1 m d (e i) (q i) U⟩

lemma initial_real {N : Shape} (a β d : ℝ) (m : ℕ+) (e : Label) (q : Site N)
    (U V : Field N) : (Bare.field a β 1 m d e q U).im = (Bare.field a β 1 m d e q V).im := by
  simp only [Bare.field,Q,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.div_im,Complex.sub_im,Y_im,mul_zero]

def started (Z : Cluster.Sample) (x : ℝ) (s : PairStep 1) : Prop :=
  Z = ⟨_,s.laws,fun U => ∏ i, s.φ i U⟩ ∧
  s.laws = Laws.start _ s.β 1 ∧ s.l = l ∧
  s.p.ε = S.setup.ε ∧ s.separation = decay S * x ∧
  (∀ i, s.w i = Bare.initialConstant S.setup * s.output * x^3) ∧
  ∀ i U V, (s.φ i U).im = (s.φ i V).im

def physical {N : Shape} (τ a β d : ℝ) (m : ℕ+) (e : Fin 2 → Label) (q : Fin 2 → Site N)
    (s : PairStep 1) : Prop :=
  s.τ = τ ∧ s.β = β ∧ s.A = (fun U => s.β * Torus.energy U) ∧
    Cells.fine s.l s.M = N ∧ HEq s.q q ∧
    ∀ i, s.φ i = Bare.field a β 1 m d (e i) (s.q i)

theorem begin_at {N M : Shape} (eq : N = Cells.fine l M)
    (hl : 2 ≤ l.val) {a β d x : ℝ} (ha : 0 < a) (hb : 0 < β) (hd : 0 < d)
    (m : ℕ+) (e : Fin 2 → Label) (q : Fin 2 → Site N)
    (a₀ : d/(a*l.val) = x) (u : (1/l.val:ℝ) * Ward.Path.length (q 1) (q 0) = x)
    (c : Bare.FirstCut S.setup S.rate S.bound M β) :
    ∃ s : PairStep 1, started S (sampleAt a β d m e q) x s ∧ s.HasCommon ∧
      physical τ a β d m e q s ∧ s.output = β / l.val := by
  subst N
  let s := c.step hl ha hb hd m e q
  refine ⟨s,⟨rfl,rfl,rfl,rfl,?_,?_,fun i => initial_real a β d m (e i) (q i)⟩,c.common,
    ⟨rfl,rfl,c.action,rfl,HEq.rfl,fun _ => rfl⟩,rfl⟩
  · rw [show s.separation = _ from c.separation hl ha hb hd m e q,u]
    rfl
  intro i
  simpa only [a₀] using c.price hl ha hb hd m e q i

variable (m : ℕ+) (j : ℕ) (hL : 0 < L)

def meshRatio (l : ℕ+) (j : ℕ) := (gap j:ℝ) / l.val

lemma ratio (l : ℕ+) :
    distance L (fraction m) / ((grid m j hL).a*l.val) = meshRatio l j := by
  have z := count_pos m j
  have p := m.property
  change distance L (fraction m) / (L/(count m j:ℝ) * l.val) = _
  unfold distance fraction meshRatio count
  push_cast
  field_simp
  ring

def geometry (g : ℝ) (s : PairStep 1) :=
  physical τ (grid m j hL).a (beta g (grid m j hL).a) (distance L (fraction m))
    (grid m j hL).ref (labels diagonal shear) (obs m j hL).node s

theorem start_physical (hl : 2 ≤ l.val) (hg : 0 < g) (a : onGrid S m j hL g) :
    ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
      s.HasCommon ∧ geometry (τ:=τ) m j hL g s ∧ meshRatio l j = running (L:=L) m g * s.output := by
  obtain ⟨M,f,⟨c⟩⟩ := a
  let o := obs m j hL
  have h : (1/l.val:ℝ) * Ward.Path.length (o.node 1) (o.node 0) = meshRatio l j := by
    rw [exact_length,meshRatio,one_div,div_eq_mul_inv,mul_comm]
  obtain ⟨s,u,common,geo,d⟩ := begin_at S f hl (grid m j hL).pos (beta_pos hg o) (geom m hL).distance_pos
    o.grid.ref (labels diagonal shear) o.node (ratio m j hL l) h c
  refine ⟨s,u,common,geo,?_⟩
  rw [d,← ratio m j hL l,Bare.spacing hg]
  rfl

theorem start_shared (hl : 2 ≤ l.val) (hg : 0 < g) (a : onGrid S m j hL g) :
    ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
      s.HasCommon ∧ meshRatio l j = running (L:=L) m g * s.output := by
  obtain ⟨s,u,h,_,d⟩ := start_physical S m j hL hl hg a
  exact ⟨s,u,h,d⟩

theorem start (hl : 2 ≤ l.val) (hg : 0 < g) (a : onGrid S m j hL g) :
    ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
      meshRatio l j = running (L:=L) m g * s.output := by
  obtain ⟨s,u,_,d⟩ := start_shared S m j hL hl hg a
  exact ⟨s,u,d⟩

#print axioms start_physical
#print axioms start_shared
#print axioms start
end YMCS.Torus.ParityClover.Grid
end
