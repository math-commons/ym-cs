import PeakEnergy
/-!
# Finite differences for isometric shifts on arbitrary real normed spaces
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
def D (h : ℝ) (S : E ≃ₗᵢ[ℝ] E) (x : E) := h⁻¹ • (S x - x)

def comm (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (x : E) :=
  (h⁻¹)^2 • (S (T x) - T (S x))

lemma commute (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (x : E) :
    D h S (D h T x) - D h T (D h S x) = comm h S T x := by
  simp only [D,comm,map_smul,map_sub,sq,← smul_smul]
  module

lemma reverse_second (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (x : E) :
    T (comm h S T.symm x) = -comm h S T (T.symm x) := by
  simp only [comm,map_smul,map_sub,LinearIsometryEquiv.apply_symm_apply]
  module

def curl (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) (i j : I) :=
  D h (A i) (v j) - D h (A j) (v i)

def div (h : ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (v : I → E) :=
  ∑ i, D h (A i).symm (v i)

#print axioms commute
#print axioms reverse_second

end YMCS.Peak.Shift
