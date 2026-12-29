import PairRatio

/-!
# Uniform rank test with a recurring pair lower bound and an octet upper bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

variable {s₁ s₂ : ℝ} {w₁ w₂ : ι → ℝ}
open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

def Window (U : Filter ι) (l n : ℕ) (p : Label) (t x₁ x₂ D : ι → ℝ) (X Y : ℝ) :=
  ∃ᶠ i in U, 0 < t i ∧ Room (layout p (t i) (x₁ i) (x₂ i)) (2*n) ∧ 0 ≤ D i ∧
    X ≤ D i * pairView l (layout p (t i) (x₁ i) (x₂ i)) (2*(2*n)) ∧
    D i ^ 4 * ‖FiniteRead.octet l (layout p (t i) (x₁ i) (x₂ i)) (2*n)‖ ≤ Y^4

lemma Window.passes (f : Window U l n p₀ w₀ w₁ w₂ D X Y) (t : Tendsto D U (𝓝 0))
    (b : 0 ≤ u) (y : 0 ≤ Y) (e : 0 ≤ ε) (v : Room (siteWord p₀ 1) (2*n))
    (g : budget r u α ε X Y < 3*u^4) :
    PassAll l r n α ε := by
  have a := ((t.mul_const (r*higher l (2*n) ε p₀ 1)).const_mul (4*u^3)).const_sub (3*u^4)
  rw [zero_mul,mul_zero,sub_zero] at a
  obtain ⟨i,⟨h,k,d,x,q⟩,z⟩ := (f.and_eventually (a.eventually (lt_mem_nhds g))).exists
  refine ⟨p₀,w₀ i,w₁ i,w₂ i,u,D i,h,b,d,k,v,?_⟩
  exact (budget_le r b α e x (mul_nonneg d (cap_nn ..)) (cap_le d y q)).trans_lt z

theorem windows (s : Scalar l r) (t : Tendsto D U (𝓝 0))
    (y : 0 ≤ Y) (g : Margin r X Y)
    (w : ∃ᶠ n in atTop, Window U l n p₀ w₀ w₁ w₂ D X Y) :
    ∃ E n ε, Ready l E n ε ∧ PassAll l r n (E n) ε := by
  obtain ⟨E,B,a,b,k⟩ := ready s
  obtain ⟨u,v,e⟩ := g
  have f : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  obtain ⟨n,z,q,c,j⟩ := (w.and_eventually (k.and
    ((f.eventually (site_valid p₀ one_pos).rooms).and
      ((budget_limit r u X Y a b).eventually (gt_mem_nhds e))))).exists
  exact ⟨E,n,B n,q,z.passes t v y q.pair.1 c j⟩

#print axioms Window.passes
#print axioms windows

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
