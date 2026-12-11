import ConsumerTheory.Basic
import ConsumerTheory.Shephard

/-!
# Roy's Identity

This file proves **Roy's Identity** connecting Walrasian demand `x(p, w)` to the partial
derivatives of the indirect utility function `v(p, w)`:
- `roy_identity_linear`: for every direction `d`, `Lv (d, 0) + Lv (0, 1) * (d · x(p, w)) = 0`.
- `roy_identity_fderiv`: when `Lv (0, 1) ≠ 0`, `d · x(p, w) = -(Lv (d, 0)) / Lv (0, 1)`.
- `roy_identity_partial`: for every commodity `i : Fin n`,
  `x(p, w)ᵢ = -(∂v/∂pᵢ (p, w)) / (∂v/∂w (p, w))`.
- `roy_identity_of_expenditure`: end-to-end derivation combining Shephard's Lemma and duality.
-/

namespace ConsumerTheory

/-- **Roy's Identity (Fréchet derivative form)**:
given the duality identity `v(q, e(q)) = u₀` in a neighborhood of `p` with `e(p) = w`,
joint differentiability of `v` at `(p, w)` with derivative `Lv`,
and Shephard's Lemma `HasFDerivAt e (dotCLM x) p`, we have:
`Lv (d, 0) + Lv (0, 1) * dot d x = 0` for every direction `d`. -/
theorem roy_identity_linear {n : ℕ} {v : (Fin n → ℝ) → ℝ → ℝ} {e : (Fin n → ℝ) → ℝ}
    {p x : Fin n → ℝ} {w u₀ : ℝ}
    {Lv : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ}
    (hdual : ∀ᶠ q in nhds p, v q (e q) = u₀)
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM x) p)
    (hv_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => v z.1 z.2) Lv (p, w))
    (d : Fin n → ℝ) :
    Lv (d, 0) + Lv (0, 1) * dot d x = 0 := by
  have hcomp_diff : HasFDerivAt (fun q => v q (e q))
      (Lv.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (dotCLM x))) p := by
    have hpair : HasFDerivAt (fun q => (q, e q))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (dotCLM x)) p :=
      (hasFDerivAt_id p).prodMk he_diff
    rw [← hep] at hv_diff
    exact hv_diff.comp p hpair
  have hconst_diff : HasFDerivAt (fun q => v q (e q)) (0 : (Fin n → ℝ) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const u₀ p).congr_of_eventuallyEq hdual
  have hzero : Lv.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (dotCLM x)) = 0 :=
    hcomp_diff.unique hconst_diff
  have hd : Lv (d, dot d x) = 0 := by
    have := congrArg (fun L => L d) hzero
    simpa [dotCLM_apply] using this
  have hsplit : (d, dot d x) = (d, (0 : ℝ)) + dot d x • ((0 : Fin n → ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm (dot d x)] at hd
  exact hd

/-- **Roy's Identity (division form)**: when marginal utility of wealth `Lv (0, 1) ≠ 0`,
`d · x = -(Lv (d, 0)) / Lv (0, 1)`. -/
theorem roy_identity_fderiv {n : ℕ} {v : (Fin n → ℝ) → ℝ → ℝ} {e : (Fin n → ℝ) → ℝ}
    {p x : Fin n → ℝ} {w u₀ : ℝ}
    {Lv : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ}
    (hdual : ∀ᶠ q in nhds p, v q (e q) = u₀)
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM x) p)
    (hv_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => v z.1 z.2) Lv (p, w))
    (hLw : Lv (0, 1) ≠ 0) (d : Fin n → ℝ) :
    dot d x = -(Lv (d, 0)) / Lv (0, 1) := by
  have hlin := roy_identity_linear hdual hep he_diff hv_diff d
  rw [eq_div_iff hLw]
  linarith

/-- **Roy's Identity (coordinate partial derivative form)**:
for each commodity `i : Fin n`,
`x i = -(∂v/∂pᵢ (p, w)) / (∂v/∂w (p, w))`. -/
theorem roy_identity_partial {n : ℕ} {v : (Fin n → ℝ) → ℝ → ℝ} {e : (Fin n → ℝ) → ℝ}
    {p x : Fin n → ℝ} {w u₀ : ℝ}
    {Lv : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ}
    (hdual : ∀ᶠ q in nhds p, v q (e q) = u₀)
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM x) p)
    (hv_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => v z.1 z.2) Lv (p, w))
    (hLw : deriv (v p) w ≠ 0) (i : Fin n) :
    x i = -(deriv (fun t : ℝ => v (Function.update p i t) w) (p i)) / deriv (v p) w := by
  have hdw : HasDerivAt (v p) (Lv (0, 1)) w := by
    have hpath : HasDerivAt (fun t : ℝ => (p, t)) ((0 : Fin n → ℝ), (1 : ℝ)) w :=
      (hasDerivAt_const w p).prodMk (hasDerivAt_id w)
    exact hv_diff.comp_hasDerivAt w hpath
  have hdp : HasDerivAt (fun t : ℝ => v (Function.update p i t) w)
      (Lv (Pi.single i (1 : ℝ), 0)) (p i) := by
    have hupd : HasDerivAt (fun t : ℝ => Function.update p i t) (Pi.single i (1 : ℝ)) (p i) := by
      simpa using hasDerivAt_update_of_hasFDerivAt (hasFDerivAt_id (𝕜 := ℝ) p) i
    have hpath : HasDerivAt (fun t : ℝ => (Function.update p i t, w))
        (Pi.single i (1 : ℝ), (0 : ℝ)) (p i) :=
      hupd.prodMk (hasDerivAt_const (p i) w)
    have hv' : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => v z.1 z.2) Lv
        (Function.update p i (p i), w) := by
      simpa using hv_diff
    exact hv'.comp_hasDerivAt (p i) hpath
  rw [hdw.deriv] at hLw ⊢
  rw [hdp.deriv]
  have hroy := roy_identity_fderiv hdual hep he_diff hv_diff hLw (Pi.single i (1 : ℝ))
  simpa [dot_single_left] using hroy

/-- **End-to-end Roy's Identity from Shephard's Lemma**: combines `shephard_lemma_fderiv` and
`roy_identity_partial` directly from `e(p) = p · h(p)` and `e(q) ≤ q · h(p)`. -/
theorem roy_identity_of_expenditure {n : ℕ} {v : (Fin n → ℝ) → ℝ → ℝ} {e : (Fin n → ℝ) → ℝ}
    {h : (Fin n → ℝ) → (Fin n → ℝ)} {p x : Fin n → ℝ} {w u₀ : ℝ}
    {Le : (Fin n → ℝ) →L[ℝ] ℝ} {Lv : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ}
    (hdual : ∀ᶠ q in nhds p, v q (e q) = u₀)
    (hep : e p = w)
    (he_eq : e p = dot p (h p))
    (he_le : ∀ q, e q ≤ dot q (h p))
    (hhx : h p = x)
    (he_diff : HasFDerivAt e Le p)
    (hv_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => v z.1 z.2) Lv (p, w))
    (hLw : deriv (v p) w ≠ 0) (i : Fin n) :
    x i = -(deriv (fun t : ℝ => v (Function.update p i t) w) (p i)) / deriv (v p) w := by
  have hL : Le = dotCLM x := by
    rw [← hhx]
    exact shephard_lemma_fderiv he_eq he_le he_diff
  rw [hL] at he_diff
  exact roy_identity_partial hdual hep he_diff hv_diff hLw i

end ConsumerTheory
