import ConsumerTheory.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Shephard's Lemma & Properties of the Hicksian Substitution Matrix

This file proves:
1. `shephard_lemma_fderiv`: if `e` is the expenditure function for utility level `u₀`
   (`e p = dot p (h p)` and `∀ q, e q ≤ dot q (h p)`) and `e` is Fréchet differentiable at `p`,
   then its Fréchet derivative is `d ↦ dot d (h p)`.
2. `shephard_lemma_partial`: coordinate form `∂e/∂pᵢ (p, u₀) = hᵢ(p, u₀)`.
3. `compensated_law_of_demand`: `(p - q) · (h p - h q) ≤ 0`.
4. `hicksian_jacobian_neg_semidef`: if `h` is Fréchet differentiable at `p` with derivative `Dh`,
   then `d · (Dh d) ≤ 0` for all `d` (negative semidefiniteness of the substitution matrix).
5. `hicksian_symmetry_fderiv`: if `e` is `C²` at `p` and `h` is its gradient near `p`, then
   `d₁ · (Dh d₂) = d₂ · (Dh d₁)` (Slutsky symmetry via Schwarz's theorem).
-/

open scoped BigOperators

namespace ConsumerTheory

/-- `x ↦ dotCLM x` as a continuous linear map `(Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)`. -/
noncomputable def dotCLM_CLM {n : ℕ} : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∑ i : Fin n,
    (ContinuousLinearMap.proj (R := ℝ) i).smulRight (ContinuousLinearMap.proj (R := ℝ) i)

@[simp]
lemma dotCLM_CLM_apply {n : ℕ} (x : Fin n → ℝ) : dotCLM_CLM x = dotCLM x := by
  ext p
  simp [dotCLM_CLM, dotCLM]

/-- **Shephard's Lemma (Fréchet derivative form)**: if `e q ≤ q · h(p)` for all `q` with equality
at `q = p`, and `e` has Fréchet derivative `L` at `p`, then `L = dotCLM (h p)`. -/
theorem shephard_lemma_fderiv {n : ℕ} {e : (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
    (he_eq : e p = dot p (h p))
    (he_le : ∀ q, e q ≤ dot q (h p))
    (he_diff : HasFDerivAt e L p) :
    L = dotCLM (h p) := by
  let φ : (Fin n → ℝ) → ℝ := fun q => dot q (h p) - e q
  have hmin : IsLocalMin φ p := by
    refine Filter.Eventually.of_forall fun q => ?_
    show φ p ≤ φ q
    simp only [φ, he_eq, sub_self]
    linarith [he_le q]
  have hφ_diff : HasFDerivAt φ (dotCLM (h p) - L) p :=
    (hasFDerivAt_dot_left (h p) p).sub he_diff
  have hzero : dotCLM (h p) - L = 0 := hmin.hasFDerivAt_eq_zero hφ_diff
  exact (sub_eq_zero.mp hzero).symm

/-- **Shephard's Lemma from EMP**: if `e` is the expenditure function (`IsHicksianDemand`) and
is Fréchet differentiable at `p` with derivative `L`, then `L d = d · h(p)` for all `d`. -/
theorem shephard_lemma_of_hicksian {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ}
    (hh : ∀ q, IsHicksianDemand u X q u₀ (h q))
    (he : ∀ q, e q = dot q (h q))
    {p : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
    (he_diff : HasFDerivAt e L p) :
    L = dotCLM (h p) :=
  shephard_lemma_fderiv (he p)
    (fun q => by rw [he q]; exact (hh q).2.2 (h p) (hh p).1 (hh p).2.1)
    he_diff

/-- **Shephard's Lemma (coordinate partial derivative form)**:
`∂e/∂pᵢ(p, u₀) = hᵢ(p, u₀)`. -/
theorem shephard_lemma_partial {n : ℕ} {e : (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
    (he_eq : e p = dot p (h p))
    (he_le : ∀ q, e q ≤ dot q (h p))
    (he_diff : HasFDerivAt e L p) (i : Fin n) :
    HasDerivAt (fun t : ℝ => e (Function.update p i t)) (h p i) (p i) := by
  have hL := shephard_lemma_fderiv he_eq he_le he_diff
  rw [hL] at he_diff
  simpa [dotCLM_apply, dot_single_left] using hasDerivAt_update_of_hasFDerivAt he_diff i

/-- **Compensated Law of Demand**: for any two price vectors `p, q`, `(p - q) · (h(p) - h(q)) ≤ 0`. -/
theorem compensated_law_of_demand {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {u₀ : ℝ} {p q hp hq : Fin n → ℝ}
    (hhp : IsHicksianDemand u X p u₀ hp)
    (hhq : IsHicksianDemand u X q u₀ hq) :
    dot (p - q) (hp - hq) ≤ 0 := by
  have h1 : dot p hp ≤ dot p hq := hhp.2.2 hq hhq.1 hhq.2.1
  have h2 : dot q hq ≤ dot q hp := hhq.2.2 hp hhp.1 hhp.2.1
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  linarith

/-- **Negative semidefiniteness of the Hicksian substitution matrix**:
if `h` solves EMP for all prices and has Fréchet derivative `Dh` at `p`, then
`d · (Dh d) ≤ 0` for every direction `d`. -/
theorem hicksian_jacobian_neg_semidef {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ}
    (hh : ∀ q, IsHicksianDemand u X q u₀ (h q))
    {p : Fin n → ℝ} {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hh_diff : HasFDerivAt h Dh p) (d : Fin n → ℝ) :
    dot d (Dh d) ≤ 0 := by
  let g : ℝ → ℝ := fun t => dot d (h (p + t • d) - h p)
  have hg_deriv : HasDerivAt g (dot d (Dh d)) (0 : ℝ) := by
    have hpath : HasDerivAt (fun t : ℝ => p + t • d) d (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    have hval : p + (0 : ℝ) • d = p := by simp
    have h1 : HasDerivAt (fun t : ℝ => h (p + t • d)) (Dh d) (0 : ℝ) :=
      (hval.symm ▸ hh_diff).comp_hasDerivAt (0 : ℝ) hpath
    have h2 : HasDerivAt (fun t : ℝ => h (p + t • d) - h p) (Dh d) (0 : ℝ) :=
      h1.sub_const (h p)
    have h3 : HasFDerivAt (fun y => dot d y) (dotCLM d) (h (p + (0 : ℝ) • d) - h p) := by
      have : (fun y => dot d y) = fun y => dot y d := by ext y; exact dot_comm d y
      rw [this]
      exact hasFDerivAt_dot_left d _
    have hcomp := h3.comp_hasDerivAt (0 : ℝ) h2
    have hval' : dotCLM d (Dh d) = dot d (Dh d) := by rw [dotCLM_apply, dot_comm]
    rw [hval'] at hcomp
    exact hcomp
  have hg_nonpos : ∀ t : ℝ, 0 < t → g t ≤ 0 := by
    intro t ht
    have hlaw := compensated_law_of_demand (hh (p + t • d)) (hh p)
    have hsub : p + t • d - p = t • d := by abel
    rw [hsub, dot_smul_left] at hlaw
    exact nonpos_of_mul_nonpos_right hlaw ht
  have htend : Filter.Tendsto (fun t : ℝ => (g t - g 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (dot d (Dh d))) := by
    have hslope := hg_deriv.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div] using hslope
  have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (g t - g 0) / t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hg0 : g 0 = 0 := by simp [g, dot]
    rw [hg0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hg_nonpos t ht) ht.le
  exact le_of_tendsto htend hle

/-- **Symmetry of the Hicksian substitution matrix (Slutsky symmetry)**:
if `e` is `C²` at `p` and `fderiv ℝ e q = dotCLM (h q)` in a neighborhood of `p`, then for any
two directions `d₁, d₂`, `d₁ · (Dh d₂) = d₂ · (Dh d₁)`. -/
theorem hicksian_symmetry_fderiv {n : ℕ} {e : (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (he_c2 : ContDiffAt ℝ 2 e p)
    (he_grad : ∀ᶠ q in nhds p, HasFDerivAt e (dotCLM (h q)) q)
    (hh_diff : HasFDerivAt h Dh p) (d₁ d₂ : Fin n → ℝ) :
    dot d₁ (Dh d₂) = dot d₂ (Dh d₁) := by
  have hsymm := he_c2.isSymmSndFDerivAt (by simp)
  have hfeq : fderiv ℝ e =ᶠ[nhds p] fun q => dotCLM_CLM (h q) :=
    he_grad.mono fun q hq => by simpa [dotCLM_CLM_apply] using hq.fderiv
  have hcomp : HasFDerivAt (fun q => dotCLM_CLM (h q)) (dotCLM_CLM.comp Dh) p :=
    dotCLM_CLM.hasFDerivAt.comp p hh_diff
  have hf2 : HasFDerivAt (fderiv ℝ e) (dotCLM_CLM.comp Dh) p :=
    hcomp.congr_of_eventuallyEq hfeq
  have h2eq : fderiv ℝ (fderiv ℝ e) p = dotCLM_CLM.comp Dh := hf2.fderiv
  have h := hsymm.eq d₂ d₁
  rw [h2eq] at h
  simpa [dotCLM_CLM_apply, dotCLM_apply] using h

end ConsumerTheory
