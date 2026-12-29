import CrossFinite

/-!
# Fourth-power transfer for the two-copy integrals

Compare the cube test directly with the signed pair integral after
division by the partition factors. A bound at any intermediate rate
on the pairs propagates with exponent four.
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


variable {δ : ℝ} {k : ℤ} {q M : ℕ} {A : ℕ → ℕ → ℕ → Prop}

def pairMagnitude (k : ℤ) (o : Mesh 1) :=
  ‖signedIntegral k o‖ / ‖Z o.sides (beta 1 o.a) k‖^2

lemma pair_magnitude_eq (k : ℤ) {o : Mesh 1} (b : PairBox q o) :
    pairMagnitude k o = o.a^8/8 * pairTotal k o := by
  rw [pairMagnitude,signed_size k b,mul_div_cancel_left₀ _
    (pow_ne_zero 2 (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)).ne')]

theorem finite_twins (u : Available A) (a : RelativeTwins k δ (1/(q:ℝ))) (m : 0 < q) :
    ∃ M : ℕ, ∀ᶠ t in schedule δ,
      pairCube k (1/(q:ℝ)) t ≤ (M*t^8)^4 ∨
      ∃ o : Mesh 1, o.a = t ∧ ChoiceBox A M o ∧
        pairCube k (1/(q:ℝ)) t ≤ 16 * (M*pairMagnitude k o)^4 := by
  obtain ⟨M,c⟩ := finite_control u ((relative_twins_iff ..).mp a) m
  refine ⟨M,?_⟩
  filter_upwards [c,seed_spacing.filter_mono inf_le_left] with t b g
  have d := (pairCube_compare k (1/(q:ℝ)) t).2
  rw [floorTerm,g] at d
  rcases b with y | ⟨o,e,j,y⟩
  · left
    refine d.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left y (by positivity)) (by norm_num)).trans ?_)
    have h : 0 ≤ ((M:ℝ)*t^8)^4 := by positivity
    linarith only [h]
  right
  refine ⟨o,e,j,d.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left y (by positivity)) (by norm_num)).trans_eq ?_)⟩
  obtain ⟨i,j,l,_,_,_,_,_,_,_,b,_⟩ := j
  rw [pair_magnitude_eq k b,e]
  ring

def PairRate (k : ℤ) (δ : ℝ) (f : ℝ → ℝ) (i j l : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in schedule δ, ∀ o : Mesh 1, o.a = t → PairBox l o →
    (o.sides 0).val = sideIndex i t → (o.sides 1).val = sideIndex j t →
      pairMagnitude k o ≤ ε * f t

lemma finite_rates (k : ℤ) (δ : ℝ) (f : ℝ → ℝ) (M : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ t in schedule δ, ∀ o : Mesh 1, o.a = t → ChoiceBox (PairRate k δ f) M o →
      pairMagnitude k o ≤ ε * f t := by
  have z : ∀ᶠ t in schedule δ, ∀ i j l : Fin (M+1), PairRate k δ f i j l →
      ∀ o : Mesh 1, o.a = t → PairBox l o → (o.sides 0).val = sideIndex i t →
      (o.sides 1).val = sideIndex j t → pairMagnitude k o ≤ ε * f t := by
    simp only [eventually_all]
    intro i j l d
    exact d ε e
  filter_upwards [z] with t y o g b
  obtain ⟨i,j,l,_,_,_,h₁,h₂,h₃,a,c,d,w⟩ := b
  subst t
  exact y ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨l,by omega⟩ a o rfl c d w


lemma fourth_rate (M : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ η * y →
      16 * (M*x)^4 ≤ ε * y^4 := by
  let r := Real.sqrt (Real.sqrt ε)
  have p : 0 < r := by unfold r; positivity
  let η := r / (2*((M:ℝ)+1))
  have d : 0 < η := by unfold η; positivity
  refine ⟨η,d,fun x y h u => ?_⟩
  have g : 0 ≤ y := nonneg_of_mul_nonneg_right (h.trans u) d
  have c : 2*((M:ℝ)*x) ≤ r*y := by
    calc
      _ ≤ 2*((M:ℝ)+1)*x := by linarith
      _ ≤ 2*((M:ℝ)+1)*(η*y) := mul_le_mul_of_nonneg_left u (by positivity)
      _ = r*y := by rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : 2*((M:ℝ)+1) ≠ 0)]
  have a : r^4 = ε := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt e.le]
  have z := pow_le_pow_left₀ (by positivity) c 4
  rw [mul_pow,mul_pow r,a] at z
  norm_num at z
  exact z

theorem transfer_rate {f : ℝ → ℝ} (u : Available (PairRate k δ f))
    (a : RelativeTwins k δ (1/(q:ℝ))) (m : 0 < q)
    (r : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in schedule δ, t^8 ≤ ε * f t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in schedule δ, pairCube k (1/(q:ℝ)) t ≤ ε * (f t)^4 := by
  obtain ⟨M,c⟩ := finite_twins u a m
  intro ε e
  obtain ⟨η,d,h⟩ := fourth_rate M e
  filter_upwards [c,finite_rates k δ f M d,r η d] with t v b g
  rcases v with y | ⟨o,z,l,y⟩
  · exact y.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans
      (h _ _ (by positivity) g))
  exact y.trans (h _ _ (by unfold pairMagnitude; positivity) (b o z l))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
