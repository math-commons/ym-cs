import CloverGram
/-! Osterwalder–Schrader positivity on the separated positive-time polynomial
domain, conditional only on the indicated marked limits. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable {J : Type} {L : Period} {X : J → Axis → ℝ}
variable {m : ℕ}

lemma half_gap {a b : ℝ} (ha : 0 < a ∧ a < 1/2) (hb : 0 < b ∧ b < 1/2) (u : ℤ) :
    a - (1-b) ≠ (u:ℝ) := by
  intro e
  have p : (-1:ℤ) < u := by exact_mod_cast (show (-1:ℝ) < u by linarith)
  have q : u < (0:ℤ) := by exact_mod_cast (show (u:ℝ) < 0 by linarith)
  omega

lemma joined_separated (hx : inHalf X) {f : Fin n → J} {g : Fin m → J}
    (hf : (L,X ∘ f) ∈ separated n) (hg : (L,X ∘ g) ∈ separated m) :
    joined L X f g ∈ separated (n+m) := by
  refine ⟨hf.1,?_⟩
  intro a b
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp only [joined,Fin.append_left,Fin.append_right,Function.comp_apply] <;> intro h
  · rename_i i j
    exact hf.2 i j (fun u => h (congrArg _ u))
  · rename_i i j
    exact ⟨2,fun u => half_gap (hx (f i)) (hx (g j)) u⟩
  · rename_i i j
    refine ⟨2,fun u t => half_gap (hx (f j)) (hx (g i)) (-u) ?_⟩
    rw [Int.cast_neg,← t,neg_sub]
    rfl
  rename_i i j
  obtain ⟨v,hv⟩ := hg.2 i j (fun u => h (congrArg _ u))
  simp only [Function.comp_apply] at hv
  refine ⟨v,fun u t => ?_⟩
  by_cases e : v = 2
  · simp only [turn,if_pos e] at t
    apply hv (-u)
    rw [Int.cast_neg]
    linarith
  simp only [turn,if_neg e] at t
  exact hv u t

def OS (F : ∀ n : ℕ, (Fin n → Label) → Samples n → ℂ) : Prop :=
  ∀ {ι J : Type} [Fintype ι] [Fintype J] {L : Period} {X : J → Axis → ℝ}, L ∈ sizes →
    inHalf X → ∀ (d : ι → ℕ) (p : ∀ i, Fin (d i) → Label) (f : ∀ i, Fin (d i) → J),
    (∀ i, (L,X ∘ f i) ∈ separated (d i)) → ∀ c : ι → ℂ,
      0 ≤ ∑ i, ∑ j, weight c p i j *
        F (d i+d j) (Fin.append (p i) (p j)) (joined L X (f i) (f j))

theorem separated_os (hg : 0 < g) (hR : 0 < R)
    {F : ∀ n : ℕ, (Fin n → Label) → Samples n → ℂ}
    (hF : ∀ n p, Returns (fieldNode (R := R)) (reading g k p) (separated n) (F n p)) :
    OS F := by
  intro ι J _ _ L X hL hx d p f hf c
  haveI := windows_exist hR hL hx
  let entry (i j : ι) (w : Window R J) :=
    reading g k (Fin.append (p i) (p j)) (observe (f i) (f j) w)
  have a (i j : ι) : Tendsto (entry i j) (windows R L X)
      (𝓝 (F _ (Fin.append (p i) (p j)) (joined L X (f i) (f j)))) :=
    ((hF _ _).2 _ (joined_separated hx (hf i) (hf j))).2.comp (observe_tendsto _ _)
  have t := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    tendsto_finsetSum (univ : Finset ι) fun j _ => (a i j).const_mul (weight c p i j)
  exact ge_of_tendsto t (Eventually.of_forall (fun w => gram hg k d p f c w))

theorem construction_with_os (hg : 0 < g) (hR : 0 < R)
    (u : FirstEstimate (k.natAbs:ℤ)) (v : SeparatedProducts (k.natAbs:ℤ)) :
    ∃ F : ∀ n : ℕ, (Fin n → Label) → Samples n → ℂ,
      (∀ n p, Returns (fieldNode (R := R)) (reading g k p) (separated n) (F n p)) ∧ OS F := by
  have t := (reduced_abs k hg hR).mpr ⟨u,v⟩
  choose F hF using t.2.2
  exact ⟨F,hF,separated_os hg hR hF⟩

end LinkRP

end YMCS.Marked
end
