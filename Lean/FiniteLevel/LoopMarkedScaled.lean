import LoopMarkedShiftExact

/-!
# Reading projected increments from scaled incoming lists
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n j : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)


variable (K₁ : Fin j → Series K) (R₁ : Fin n → Prop) (R₂ : Fin j → Prop)
    (y k z₁ : ℝ) (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)

def scaledSum := ∑ i, blend R₁ k y F i

include w in
lemma increment_scale (v : Slot l M → ℝ) (x : J → ℂ) (hv : ∀ i, |v i| ≤ 1) (hx : disk x) :
    increment S v x (k • R) = k • increment S v x R := by
  unfold increment
  rw [ev_eq _ (disk_row p hσ a S w v x hv hx),
      ev_eq _ (disk_row p hσ a S w 0 x (by simp) hx),
      ev_eq _ (disk_row p hσ a S w v x hv hx),
      ev_eq _ (disk_row p hσ a S w 0 x (by simp) hx),map_smul,map_smul,smul_sub]

include src w in
lemma scaled_all (x : J → ℂ) (hx : disk x) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    all_values s (blend R₁ k y (fun i => subst (F i) S)) ε x X =
      increment S (highArgument (scaleHigh s) ε X) x (scaledSum F R₁ y k) := by
  rw [scaledSum,increment_sum p hσ a S _ w _ _ (high_unit src _ hX) hx]
  apply sum_congr rfl
  intro i _
  rw [blend,blend,read_scale,increment_actual p hσ a S _ src w _ hX x hx,
    increment_scale p hσ a S _ _ w _ x (high_unit src X hX) hx,Complex.real_smul]

def relativeMass (F R : Series K) (s : Scale l m H) (G : Field (fine l M) → ℂ)
    (ε δ : ℝ) (r : Here E e t b) :=
  Complex.log (markMass e S (F + R) s G ε δ r / markMass e S F s G ε δ r)

include src w in
lemma scaled_relative (r : Here E e t b) {d : ℂ}
    (h : LogRead (δ/ε) (biased s (blend R₁ 1 y (fun i => subst (F i) S))
      E t G ε δ r.x r.form)
      (all_values s (blend R₂ k z₁ (fun i => subst (K₁ i) S)) ε r.x) 1 d) :
    d = relativeMass e S (scaledSum F R₁ y 1) (scaledSum K₁ R₂ z₁ k) s G ε δ r := by
  obtain ⟨hp,hq,_⟩ := physical_disc src
  have eq (C D : Modes l M → ℂ) (g : ∀ X ∈ Gibbs.box (Free l M) (δ/ε), C X = D X) :
      partition (δ/ε) C = partition (δ/ε) D :=
    integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple)
      (div_pos hq hp)).full.mono g)
  rw [h.2.2,relativeMass,markMass,markMass]
  apply congrArg Complex.log
  congr 1
  · apply eq
    intro X hX
    rw [twist,biased,loaded,one_mul,mul_assoc,← Complex.exp_add,
      scaled_all p hσ a S F R₁ y 1 src w _ r.unit X hX,
      scaled_all p hσ a S K₁ R₂ z₁ k src w _ r.unit X hX]
    have y₁ := high_unit src X hX
    have h₁ := disk_row p hσ a S w _ _ y₁ r.unit
    have h₂ := disk_row p hσ a S w 0 _ (by simp) r.unit
    simp only [increment,ev_eq _ h₁,ev_eq _ h₂,map_add]
    congr 2
    abel
  apply eq
  intro X hX
  rw [biased,loaded,scaled_all p hσ a S F R₁ y 1 src w _ r.unit X hX]

#print axioms increment_scale
#print axioms scaled_all
#print axioms scaled_relative
end YMCS.Torus.WilsonLoop.Marked
