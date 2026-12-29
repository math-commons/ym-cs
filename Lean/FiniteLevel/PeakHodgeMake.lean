import PeakHodgeElliptic
/-!
# Reindex a stencil by an arbitrary finite set and enlarge its bound
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}

theorem row_make (i : α → Axis) (y : α → Site M) (L a : α → ℝ)
    (p : ∀ j, 1 ≤ L j) (e : ∀ j, Hops h (h*L j) (y j))
    (v : ∑ j, |a j| * (L j)^2 ≤ K)
    (d : ∀ F, A₀ F = ∑ j, (a j) • slide (y j) (F (i j))) : Row A₀ h K := by
  let s := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α,i ∘ s,y ∘ s,L ∘ s,a ∘ s,fun j => p _,fun j => e _,?_,?_⟩
  · exact (Equiv.sum_comp s (fun j => |a j| * (L j)^2)).trans_le v
  intro F
  exact (d F).trans (Equiv.sum_comp s (fun j => a j • slide (y j) (F (i j)))).symm

lemma Row.enlarge (f : Row A₀ h K) (e : K ≤ G) : Row A₀ h G := by
  obtain ⟨n,i,y,L,a,p,v,z,d⟩ := f
  exact ⟨n,i,y,L,a,p,v,z.trans e,d⟩

lemma Row.neg (f : Row A₀ h K) : Row (fun V => -A₀ V) h K := by
  obtain ⟨n,i,y,L,a,p,v,z,d⟩ := f
  refine row_make i y L (fun j => -a j) p v ?_ ?_
  · simpa only [abs_neg] using z
  intro V
  simp only [d,neg_smul,sum_neg_distrib]

theorem Row.add {B₀ : (Axis → Uniform M) → Uniform M}
    (f : Row A₀ h K) (g : Row B₀ h G) :
    Row (fun V => A₀ V + B₀ V) h (K+G) := by
  obtain ⟨n,i,y,L,a,p,v,z,d⟩ := f
  obtain ⟨m,j,w,T,b,q₀,u,r,e⟩ := g
  refine row_make (Sum.elim i j) (Sum.elim y w) (Sum.elim L T) (Sum.elim a b) ?_ ?_ ?_ ?_
  · rintro (k|k)
    · exact p k
    · exact q₀ k
  · rintro (k|k)
    · exact v k
    · exact u k
  · rw [Fintype.sum_sum_type]
    exact add_le_add z r
  intro F
  rw [Fintype.sum_sum_type,d,e]
  rfl

#print axioms row_make
#print axioms Row.add

end YMCS.Peak.Lattice
