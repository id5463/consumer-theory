import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function

/-!
# Foundations of Classical Consumer Theory

This file defines the basic objects of classical microeconomic consumer theory over a finite
commodity space `Fin n → ℝ`:
- `dot p x`: expenditure `∑ i, p i * x i` as a bilinear pairing and continuous linear map.
- `IsWalrasianDemand`: solutions to the Utility Maximization Problem (UMP).
- `IsHicksianDemand`: solutions to the Expenditure Minimization Problem (EMP).
- `LocallyNonsatiated`: local nonsatiation of preferences.
- `walras_law`: Walras' Law (budget exhaustion under local nonsatiation).
- Homogeneity of degree 0 of Walrasian and Hicksian demand, homogeneity of degree 1 and concavity
  of the expenditure function.
- `hasDerivAt_update_of_hasFDerivAt`: bridge from Fréchet derivatives to coordinate partial
  derivatives via `Function.update`.
-/

open scoped BigOperators

namespace ConsumerTheory

/-- Expenditure / inner pairing `p · x = ∑ i, p i * x i` on `Fin n → ℝ`. -/
def dot {n : ℕ} (p x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * x i

lemma dot_comm {n : ℕ} (p x : Fin n → ℝ) : dot p x = dot x p := by
  simp only [dot, mul_comm]

lemma dot_add_left {n : ℕ} (p q x : Fin n → ℝ) : dot (p + q) x = dot p x + dot q x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (p x y : Fin n → ℝ) : dot p (x + y) = dot p x + dot p y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {n : ℕ} (p q x : Fin n → ℝ) : dot (p - q) x = dot p x - dot q x := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {n : ℕ} (p x y : Fin n → ℝ) : dot p (x - y) = dot p x - dot p y := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {n : ℕ} (c : ℝ) (p x : Fin n → ℝ) : dot (c • p) x = c * dot p x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {n : ℕ} (c : ℝ) (p x : Fin n → ℝ) : dot p (c • x) = c * dot p x := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_single_left {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    dot (Pi.single i (1 : ℝ)) x = x i := by
  simp [dot, Pi.single_apply]

lemma dot_single_right {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    dot p (Pi.single i (1 : ℝ)) = p i := by
  rw [dot_comm, dot_single_left]

/-- `p ↦ dot p x` as a continuous linear map `(Fin n → ℝ) →L[ℝ] ℝ`. -/
def dotCLM {n : ℕ} (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, x i • ContinuousLinearMap.proj (R := ℝ) i

@[simp]
lemma dotCLM_apply {n : ℕ} (x p : Fin n → ℝ) : dotCLM x p = dot p x := by
  simp only [dotCLM, dot, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, mul_comm]

lemma hasFDerivAt_dot_left {n : ℕ} (x p : Fin n → ℝ) :
    HasFDerivAt (fun q => dot q x) (dotCLM x) p := by
  have h : (fun q => dot q x) = ⇑(dotCLM x) := by ext q; exact (dotCLM_apply x q).symm
  rw [h]
  exact (dotCLM x).hasFDerivAt

lemma continuous_dot_right {n : ℕ} (p : Fin n → ℝ) : Continuous (fun x => dot p x) := by
  have h : (fun x => dot p x) = ⇑(dotCLM p) := by ext x; rw [dotCLM_apply, dot_comm]
  rw [h]
  exact (dotCLM p).continuous

lemma update_eq_add_smul_single {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update p i t = p + (t - p i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Bridge from Fréchet differentiability on `Fin n → ℝ` to coordinate partial derivatives. -/
lemma hasDerivAt_update_of_hasFDerivAt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {L : (Fin n → ℝ) →L[ℝ] E} {p : Fin n → ℝ}
    (hf : HasFDerivAt f L p) (i : Fin n) :
    HasDerivAt (fun t : ℝ => f (Function.update p i t)) (L (Pi.single i (1 : ℝ))) (p i) := by
  let eᵢ : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hpath : HasDerivAt (fun t : ℝ => p + (t - p i) • eᵢ) eᵢ (p i) := by
    have h1 : HasDerivAt (fun t : ℝ => t - p i) 1 (p i) := (hasDerivAt_id (p i)).sub_const (p i)
    have h2 : HasDerivAt (fun t : ℝ => (t - p i) • eᵢ) eᵢ (p i) := by
      simpa using h1.smul_const eᵢ
    simpa using h2.const_add p
  have hval : p + (p i - p i) • eᵢ = p := by simp
  have hcomp : HasDerivAt (fun t : ℝ => f (p + (t - p i) • eᵢ)) (L eᵢ) (p i) :=
    (hval.symm ▸ hf).comp_hasDerivAt (p i) hpath
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [eᵢ, update_eq_add_smul_single]

/-- Local nonsatiation of a utility function `u` on a consumption set `X`:
in every neighborhood of any `x ∈ X`, there is a strictly preferred bundle `y ∈ X`. -/
def LocallyNonsatiated {n : ℕ} (u : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ y ∈ X, ‖y - x‖ < ε ∧ u x < u y

/-- Solution to the **Utility Maximization Problem (UMP)** at prices `p` and wealth `w`. -/
def IsWalrasianDemand {n : ℕ} (u : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ))
    (p : Fin n → ℝ) (w : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ X ∧ dot p x ≤ w ∧ ∀ y ∈ X, dot p y ≤ w → u y ≤ u x

/-- Solution to the **Expenditure Minimization Problem (EMP)** at prices `p` and utility target `u₀`. -/
def IsHicksianDemand {n : ℕ} (u : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ))
    (p : Fin n → ℝ) (u₀ : ℝ) (h : Fin n → ℝ) : Prop :=
  h ∈ X ∧ u₀ ≤ u h ∧ ∀ y ∈ X, u₀ ≤ u y → dot p h ≤ dot p y

/-- **Walras' Law**: under local nonsatiation, every Walrasian demand exhausts the budget `p · x = w`. -/
theorem walras_law {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (hlns : LocallyNonsatiated u X) {p : Fin n → ℝ} {w : ℝ} {x : Fin n → ℝ}
    (hx : IsWalrasianDemand u X p w x) :
    dot p x = w := by
  by_contra hne
  have hlt : dot p x < w := lt_of_le_of_ne hx.2.1 hne
  have hcont : ContinuousAt (fun y => dot p y) x := (continuous_dot_right p).continuousAt
  have hopen : ∀ᶠ y in nhds x, dot p y < w := hcont.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hopen
  obtain ⟨ε, hε_pos, hε⟩ := hopen
  obtain ⟨y, hyX, hy_dist, hy_u⟩ := hlns x hx.1 ε hε_pos
  have hy_budget : dot p y ≤ w := (hε (by simpa [dist_eq_norm] using hy_dist)).le
  linarith [hx.2.2 y hyX hy_budget]

/-- **Homogeneity of degree 0 of Walrasian demand**: scaling `(p, w)` by `t > 0` preserves UMP solutions. -/
theorem walrasian_homog_zero {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {p : Fin n → ℝ} {w t : ℝ} (ht : 0 < t) {x : Fin n → ℝ}
    (hx : IsWalrasianDemand u X p w x) :
    IsWalrasianDemand u X (t • p) (t * w) x := by
  refine ⟨hx.1, ?_, ?_⟩
  · rw [dot_smul_left]
    exact mul_le_mul_of_nonneg_left hx.2.1 ht.le
  · intro y hyX hy
    rw [dot_smul_left] at hy
    exact hx.2.2 y hyX (le_of_mul_le_mul_left hy ht)

/-- **Homogeneity of degree 0 of Hicksian demand**: scaling `p` by `t > 0` preserves EMP solutions. -/
theorem hicksian_homog_zero {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {p : Fin n → ℝ} {u₀ t : ℝ} (ht : 0 < t) {h : Fin n → ℝ}
    (hh : IsHicksianDemand u X p u₀ h) :
    IsHicksianDemand u X (t • p) u₀ h := by
  refine ⟨hh.1, hh.2.1, ?_⟩
  intro y hyX hy
  rw [dot_smul_left, dot_smul_left]
  exact mul_le_mul_of_nonneg_left (hh.2.2 y hyX hy) ht.le

/-- **Homogeneity of degree 1 of the expenditure function**: if `e` attains minimal expenditure on
`{y ∈ X | u₀ ≤ u y}`, then `e (t • p) = t * e p` for `t > 0`. -/
theorem expenditure_homog_one {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ} {u₀ : ℝ}
    (he : ∀ p, ∃ h, IsHicksianDemand u X p u₀ h ∧ e p = dot p h)
    {p : Fin n → ℝ} {t : ℝ} (ht : 0 < t) :
    e (t • p) = t * e p := by
  obtain ⟨h₁, hh₁, he₁⟩ := he p
  obtain ⟨h₂, hh₂, he₂⟩ := he (t • p)
  have hle1 : e (t • p) ≤ t * e p := by
    rw [he₂, he₁, ← dot_smul_left]
    exact hh₂.2.2 h₁ hh₁.1 hh₁.2.1
  have hle2 : t * e p ≤ e (t • p) := by
    rw [he₁, he₂, dot_smul_left]
    exact mul_le_mul_of_nonneg_left (hh₁.2.2 h₂ hh₂.1 hh₂.2.1) ht.le
  linarith

/-- **Concavity of the expenditure function in prices**: as the pointwise infimum of linear
expenditure functions `p ↦ p · y`, the expenditure function is concave on `Fin n → ℝ`. -/
theorem expenditure_concave {n : ℕ} {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ} {u₀ : ℝ}
    (he : ∀ p, ∃ h, IsHicksianDemand u X p u₀ h ∧ e p = dot p h) :
    ConcaveOn ℝ Set.univ e := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb _
  obtain ⟨hp, hhp, hep⟩ := he p
  obtain ⟨hq, hhq, heq⟩ := he q
  obtain ⟨hm, hhm, hem⟩ := he (a • p + b • q)
  have h1 : dot p hp ≤ dot p hm := hhp.2.2 hm hhm.1 hhm.2.1
  have h2 : dot q hq ≤ dot q hm := hhq.2.2 hm hhm.1 hhm.2.1
  calc a • e p + b • e q
      = a * dot p hp + b * dot q hq := by simp [hep, heq]
    _ ≤ a * dot p hm + b * dot q hm :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = dot (a • p + b • q) hm := by rw [dot_add_left, dot_smul_left, dot_smul_left]
    _ = e (a • p + b • q) := hem.symm

end ConsumerTheory
