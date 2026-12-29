import RootError
import PatchLaw

/-!
# The allocated difference from the actual measures

The spatial input on each deleted monomial has two alternatives. On
the folded grid a deleted monomial may be long in the cover even when
every one of its projected slots is near the root.
-/

namespace YMCS.LocalRoot
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities RootError
noncomputable section

variable {ι α E Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [DecidableEq Y] [PseudoMetricSpace Y] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (x : ι) {v w : α → ℂ} {D : α → ℝ} {σ ν ε r : ℝ}
    {p : ι → Y} {L : α → Finset Y}

def points (p : ι → Y) (L : α → Finset Y) (x : ι) (m : α →₀ ℕ) :=
  insert (p x) (sites L m.support)

def spread (p : ι → Y) (L : α → Finset Y) (x : ι) (m : α →₀ ℕ) :=
  ((points p L x m) ×ˢ (points p L x m)).sup'
    ⟨(p x,p x),mem_product.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩⟩
    (fun y => dist y.1 y.2)

omit [LinearOrder ι] [Fintype ι] [DecidableEq α] [Countable α] in
theorem positive (m : α →₀ ℕ) : 0 ≤ spread p L x m := by
  have h : (p x,p x) ∈ points p L x m ×ˢ points p L x m :=
    mem_product.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩
  exact dist_nonneg.trans (le_sup' (fun y : Y × Y => dist y.1 y.2) h)

structure Geometry (S : α → Finset ι) (p : ι → Y) (L : α → Finset Y)
    (x : ι) (v w : α → ℂ) (D : α → ℝ) (r : ℝ) : Prop where
  nn : ∀ i, 0 ≤ D i
  inc : ∀ i, ∀ j ∈ S i, p j ∈ L i
  diam : ∀ i, ∀ a ∈ L i, ∀ b ∈ L i, dist a b ≤ D i
  out : ∀ i, v i ≠ w i → r ≤ D i ∨ ∃ y ∈ L i, r ≤ dist y (p x)

include dim row slack

theorem reach {A : Finset ι} (hx : x ∈ A) (G : Geometry V.S p L x v w D r) (m : α →₀ ℕ)
    (ne : power v m ≠ power w m) (nz : coeff V P μ A x m ≠ 0) :
    spread p L x m ≤ length D m ∧ r ≤ length D m := by
  have h {a b : Y} (ha : a ∈ points p L x m) (hb : b ∈ points p L x m) :
      dist a b ≤ length D m := diameter V P μ dim row slack hx G.inc G.nn G.diam nz ha hb
  constructor
  · unfold spread
    apply sup'_le
    intro a ha
    exact h (mem_product.mp ha).1 (mem_product.mp ha).2
  by_contra! bad
  apply ne
  unfold power Finsupp.prod
  apply prod_congr rfl
  intro i hi
  have equal : v i = w i := by
    by_contra n
    rcases G.out i n with far|⟨y,hy,far⟩
    · exact (not_le.mpr bad) (far.trans
        ((single_le_sum (fun j _ => G.nn j) hi).trans (count G.nn m)))
    · have a : y ∈ points p L x m := mem_insert_of_mem (term_sub L hi hy)
      exact (not_le.mpr bad) (far.trans (h a (mem_insert_self _ _)))
  simp only [equal]

theorem bound (G : Geometry V.S p L x v w D r) (H : Change v w D (σ+ν) ε)
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) :
    let cost := fun m => ‖piece V P μ x v m - piece V P μ x w m‖ * exp (σ*spread p L x m)
    Summable cost ∧ (∑' m, cost m) ≤ ε * exp (-(ν*r))*(P.t/P.u)^2 ∧
      ‖part (parts V P μ v) x - part (parts V P μ w) x‖ ≤
        ε * exp (-(ν*r))*(P.t/P.u)^2 :=
  estimate V P μ x H dim row slack hs hn G.nn (positive x) (reach V P μ dim row slack x (mem_univ x) G)

omit dim row slack [DecidableEq α] [Countable α] [BorelSpace E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem at_zero (m : α →₀ ℕ) : piece V P μ x (fun _ => 0) m = 0 := by
  rcases eq_empty_or_nonempty m.support with e|⟨a,ha⟩
  · simp [piece,e,sites]
  have kill : power (fun _ => (0:ℂ)) m = 0 := by
    unfold power Finsupp.prod
    apply prod_eq_zero ha
    simp only [zero_pow (Finsupp.mem_support_iff.mp ha)]
  simp [piece,values,kill]

omit row in
theorem rooted {A : Type*} [Fintype A] [DecidableEq A]
    {c M : ℝ} {N k : ℕ} {y : α → A} {d : ι → A → ℝ} {b : α → ℝ}
    (B : RootCount.Budget V P σ c N k M y d b D)
    (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ a ∈ L i, ∀ z ∈ L i, dist a z ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1) :
    let cost := fun m => ‖piece V P μ x v m‖ * exp (σ*spread p L x m)
    Summable cost ∧ (∑' m, cost m) ≤ (P.t/P.u)^2 ∧
    Complex.exp (∑ z, part (parts V P μ v) z) = actual V P μ univ v := by
  have h : Change v (fun _ => 0) D (σ+0) 1 :=
    ⟨zero_le_one,by simpa,fun i _ => ⟨rfl,by simpa using hv i⟩⟩
  have g : Geometry V.S p L x v (fun _ => 0) D 0 :=
    ⟨nn,inc,diam,fun i _ => Or.inl (nn i)⟩
  have u := RootCount.row B
  have t := bound V P μ dim u slack x g h B.rate.le le_rfl
  have zero := at_zero V P μ x
  refine ⟨?_,?_,reconstruct V P μ dim u slack v
    (RootError.disk h (add_nonneg B.rate.le le_rfl) nn).1⟩
  · simpa only [zero,sub_zero] using t.1
  · simpa [zero] using t.2.1

end
end YMCS.LocalRoot
