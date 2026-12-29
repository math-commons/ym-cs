import PeakTestEnergy
/-!
# Compression with a remainder proportional to the auxiliary step times the volume
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

lemma Chart.grow (p : Chart U r) (hr : 0 ≤ r) (hs : r ≤ s) : Chart U s :=
  ⟨fun e => (p.links e).trans hs,
    fun x i j => (p.cap x i j).trans (pow_le_pow_left₀ hr hs 2)⟩

def testCost (M : Shape) (K J : ℝ) :=
  2 * currentCost K J * 3^5 * (Fintype.card (Site M):ℝ)

theorem CurrentEstimate.test (z : CurrentEstimate paths A₀ R J)
    (f : ChartFloor A₀ t c) (hc : 0 ≤ c) (hk : 0 ≤ K) (a : Matched P paths K)
    (sym : SymmetricForm P 1) (p : Bounded E)
    (hh : 0 < h) (sm : 3*h ≤ 1/4) (u₀ : 20*(3*h) ≤ R) (v₀ : 3*h ≤ t) :
    let F := dual (testField E h) h
    c * pairing 1 F F ≤ form P 1 F F + testCost M K J * h := by
  have q₀ : 0 < 3*h := by positivity
  have q₁ := p.chart hh (by linarith)
  have z₀ := f.lower hc hh (q₁.grow q₀.le v₀)
  have z₁ := z.integrate (T:=univ) (fun x hx => (hx (mem_univ x)).elim)
    (blank_chart M _ q₀.le) q₁ q₀ sm zero_lt_one u₀ hk a sym
  rw [flat_blank,sub_zero,flat_raw _ zero_lt_one,raw_eq _ hh,quadratic,
    form_smul,form_smul_left,card_univ] at z₁
  dsimp only [testCost]
  apply le_of_mul_le_mul_left _ (pow_pos hh 4)
  linarith only [z₀,z₁]

#print axioms CurrentEstimate.test

end YMCS.Peak.Lattice
