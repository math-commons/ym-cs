import ElementaryChoice

/-!
# Two-point contrasts with explicit errors on a marked finite cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ}
open FiniteRead (placedPair validPair Sized threshold octet)
variable {H₀ K₀ σ ε ν : ℝ} {j₀ : Bool} {N₀ : Plan 2} {E₀ : Mesh 1 → ℝ}

def finiteSignal (l n : ℕ) (j : Bool) :=
  contrast j (view l (nearPair j) n n n) (view l (farPair j) n n n)

def Found (l n : ℕ) (α : ℝ) :=
  ∃ (j : Bool) (H K : ℝ), Sized l (nearPair j) n H ∧ Sized l (farPair j) n K ∧
    cost j α H K < finiteSignal l n j

def Controls (l n : ℕ) (α : ℝ) :=
  ∀ (P : Plan 2) (H : ℝ), Valid P → Sized l P n H →
    dist (plane l P) (view l P n n n) ≤ α*H

lemma contrast_bound (j : Bool) {a b x y : ℂ} {α H K : ℝ}
    (v : dist a x ≤ α*H) (w : dist b y ≤ α*K) :
    contrast j x y - contrast j a b ≤ cost j α H K := by
  have p : |a.re-x.re| ≤ α*H := by
    rw [dist_eq_norm] at v
    exact (Complex.abs_re_le_norm _).trans v
  have q : |b.re-y.re| ≤ α*K := by
    rw [dist_eq_norm] at w
    exact (Complex.abs_re_le_norm _).trans w
  cases j <;> simp only [contrast,cost,Bool.false_eq_true,if_true,if_false] <;>
    linarith [(abs_le.mp p).1,(abs_le.mp q).2]

theorem Found.survives (s : Scalar l r) (c : Controls l n α) (t : Found l n α) :
    Survives l := by
  obtain ⟨j,H,K,v,w,d⟩ := t
  have b : finiteSignal l n j - signal l j ≤ cost j α H K :=
    contrast_bound j (c _ _ (near_valid j) v) (c _ _ (far_valid j) w)
  exact (choice_iff s).mpr ⟨j,by linarith⟩

lemma contrast_limit {ι : Type*} {G : Filter ι} {u v : ι → ℂ} {a b : ℂ} (j : Bool)
    (x : Tendsto u G (𝓝 a)) (y : Tendsto v G (𝓝 b)) :
    Tendsto (fun i => contrast j (u i) (v i)) G (𝓝 (contrast j a b)) := by
  have w := (Complex.continuous_re.tendsto a).comp x
  cases j
  · exact w.sub ((Complex.continuous_re.tendsto b).comp y)
  exact w

theorem late_found (s : Scalar l r) (h : Survives l) (p : 0 < μ) (d : ℕ) (C : ℝ) :
    ∀ᶠ n in atTop, Found l n (C * threshold d μ n) := by
  obtain ⟨j,g⟩ := (choice_iff s).mp h
  obtain ⟨Y,a,y⟩ := FiniteRead.octet_bound s (near_valid j) p d
  obtain ⟨X,b,x⟩ := FiniteRead.octet_bound s (far_valid j) p d
  obtain ⟨ρ,_,q⟩ := infinite_words s
  have t := contrast_limit j (q _ (near_valid j)).1 (q _ (far_valid j)).1
  have w : Tendsto (fun n => cost j (C * threshold d μ n) (Y n) (X n)) atTop (𝓝 0) := by
    cases j
    · have m := (y.add x).const_mul C
      rw [zero_add,mul_zero] at m
      exact m.congr fun i => by simp only [cost,Bool.false_eq_true,if_false];ring
    have m := y.const_mul C
    rw [mul_zero] at m
    exact m.congr fun i => by simp only [cost,if_true];ring
  filter_upwards [a,b,w.eventually_lt t g] with n i u z
  exact ⟨j,_,_,i,u,z⟩

#print axioms contrast_bound
#print axioms Found.survives
#print axioms contrast_limit
#print axioms late_found

end YMCS.Marked.InfiniteBox.Elementary
