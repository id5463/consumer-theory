import ConsumerTheory.Basic
import ConsumerTheory.Shephard

/-!
# The Slutsky Equation & Slutsky Matrix Properties

This file proves:
1. `slutsky_equation_fderiv`: Fréchet derivative form of the Slutsky decomposition:
   `Dx (d, 0) = Dh d - (d · x(p, w)) • Dx (0, 1)`.
2. `slutsky_equation_partial`: coordinate form for all commodities `i, j : Fin n`:
   `∂xᵢ/∂pⱼ (p, w) = ∂hᵢ/∂pⱼ (p, u₀) - xⱼ(p, w) * ∂xᵢ/∂w (p, w)`.
3. `slutskyMatrixEntry`: the observable Slutsky matrix entry
   `Sᵢⱼ(p, w) = ∂xᵢ/∂pⱼ (p, w) + xⱼ(p, w) * ∂xᵢ/∂w (p, w)`.
4. `slutsky_matrix_neg_semidef`: negative semidefiniteness `∑ i, ∑ j, d i * Sᵢⱼ * d j ≤ 0`.
5. `slutsky_matrix_symm`: symmetry `Sᵢⱼ(p, w) = Sⱼᵢ(p, w)` when `e` is `C²`.
-/

open scoped BigOperators

namespace ConsumerTheory

/-- **Slutsky Equation (Fréchet derivative form)**:
from the duality identity `h(q) = x(q, e(q))` near `p` with `e(p) = w`, joint differentiability
of `x` at `(p, w)` with derivative `Dx`, and Shephard's Lemma `HasFDerivAt e (dotCLM (x p w)) p`,
`h` is Fréchet differentiable at `p` and for every direction `d`:
`Dx (d, 0) = Dh d - (dot d (x p w)) • Dx (0, 1)`. -/
theorem slutsky_equation_fderiv {n : ℕ}
    {x : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ}
    {p : Fin n → ℝ} {w : ℝ}
    {Dx : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ)}
    {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hdual : ∀ᶠ q in nhds p, h q = x q (e q))
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM (x p w)) p)
    (hx_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => x z.1 z.2) Dx (p, w))
    (hh_diff : HasFDerivAt h Dh p)
    (d : Fin n → ℝ) :
    Dx (d, 0) = Dh d - (dot d (x p w)) • Dx (0, 1) := by
  have hcomp_diff : HasFDerivAt (fun q => x q (e q))
      (Dx.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (dotCLM (x p w)))) p := by
    have hpair : HasFDerivAt (fun q => (q, e q))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (dotCLM (x p w))) p :=
      (hasFDerivAt_id p).prodMk he_diff
    rw [← hep] at hx_diff
    exact hx_diff.comp p hpair
  have hcomp_h : HasFDerivAt (fun q => x q (e q)) Dh p :=
    hh_diff.congr_of_eventuallyEq (hdual.mono fun q hq => hq.symm)
  have heq : Dx.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (dotCLM (x p w))) = Dh :=
    hcomp_diff.unique hcomp_h
  have hd : Dx (d, dot d (x p w)) = Dh d := by
    have := congrArg (fun L => L d) heq
    simpa [dotCLM_apply] using this
  have hsplit : (d, dot d (x p w)) = (d, (0 : ℝ)) + dot d (x p w) • ((0 : Fin n → ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul] at hd
  exact eq_sub_of_add_eq hd

/-- Observable Slutsky matrix entry `Sᵢⱼ(p, w) = ∂xᵢ/∂pⱼ (p, w) + xⱼ(p, w) * ∂xᵢ/∂w (p, w)`. -/
noncomputable def slutskyMatrixEntry {n : ℕ} (x : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (p : Fin n → ℝ) (w : ℝ) (i j : Fin n) : ℝ :=
  deriv (fun t : ℝ => x (Function.update p j t) w i) (p j) +
    x p w j * deriv (fun t : ℝ => x p t i) w

/-- **Slutsky Equation (coordinate partial derivative form)**:
for every pair of commodities `i, j : Fin n`,
`∂xᵢ/∂pⱼ (p, w) = ∂hᵢ/∂pⱼ (p) - xⱼ(p, w) * ∂xᵢ/∂w (p, w)`. -/
theorem slutsky_equation_partial {n : ℕ}
    {x : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ}
    {p : Fin n → ℝ} {w : ℝ}
    {Dx : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ)}
    {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hdual : ∀ᶠ q in nhds p, h q = x q (e q))
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM (x p w)) p)
    (hx_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => x z.1 z.2) Dx (p, w))
    (hh_diff : HasFDerivAt h Dh p)
    (i j : Fin n) :
    deriv (fun t : ℝ => x (Function.update p j t) w i) (p j) =
      deriv (fun t : ℝ => h (Function.update p j t) i) (p j) -
        x p w j * deriv (fun t : ℝ => x p t i) w := by
  let projᵢ : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hproj : ∀ (f : ℝ → (Fin n → ℝ)) (v : Fin n → ℝ) (t₀ : ℝ),
      HasDerivAt f v t₀ → HasDerivAt (fun t => f t i) (v i) t₀ := fun f v t₀ hf =>
    projᵢ.hasFDerivAt.comp_hasDerivAt t₀ hf
  have hdx_p : HasDerivAt (fun t => x (Function.update p j t) w)
      (Dx (Pi.single j (1 : ℝ), 0)) (p j) := by
    have hupd : HasDerivAt (fun t : ℝ => Function.update p j t) (Pi.single j (1 : ℝ)) (p j) := by
      simpa using hasDerivAt_update_of_hasFDerivAt (hasFDerivAt_id (𝕜 := ℝ) p) j
    have hpath : HasDerivAt (fun t : ℝ => (Function.update p j t, w))
        (Pi.single j (1 : ℝ), (0 : ℝ)) (p j) :=
      hupd.prodMk (hasDerivAt_const (p j) w)
    have hx' : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => x z.1 z.2) Dx
        (Function.update p j (p j), w) := by
      simpa using hx_diff
    exact hx'.comp_hasDerivAt (p j) hpath
  have hdx_w : HasDerivAt (fun t => x p t) (Dx (0, 1)) w := by
    have hpath : HasDerivAt (fun t : ℝ => (p, t)) ((0 : Fin n → ℝ), (1 : ℝ)) w :=
      (hasDerivAt_const w p).prodMk (hasDerivAt_id w)
    exact hx_diff.comp_hasDerivAt w hpath
  have hdh_p : HasDerivAt (fun t => h (Function.update p j t))
      (Dh (Pi.single j (1 : ℝ))) (p j) :=
    hasDerivAt_update_of_hasFDerivAt hh_diff j
  rw [(hproj _ _ _ hdx_p).deriv, (hproj _ _ _ hdh_p).deriv, (hproj _ _ _ hdx_w).deriv]
  have hf := slutsky_equation_fderiv hdual hep he_diff hx_diff hh_diff (Pi.single j (1 : ℝ))
  have hfi := congrArg (fun v : Fin n → ℝ => v i) hf
  simpa [dot_single_left] using hfi

/-- **Slutsky matrix equals Hicksian Jacobian**:
`Sᵢⱼ(p, w) = (Dh (eⱼ))ᵢ`. -/
theorem slutskyMatrixEntry_eq_hicksian {n : ℕ}
    {x : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ}
    {p : Fin n → ℝ} {w : ℝ}
    {Dx : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ)}
    {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hdual : ∀ᶠ q in nhds p, h q = x q (e q))
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM (x p w)) p)
    (hx_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => x z.1 z.2) Dx (p, w))
    (hh_diff : HasFDerivAt h Dh p)
    (i j : Fin n) :
    slutskyMatrixEntry x p w i j = Dh (Pi.single j (1 : ℝ)) i := by
  let projᵢ : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hpart := slutsky_equation_partial hdual hep he_diff hx_diff hh_diff i j
  have hdh : HasDerivAt (fun t => h (Function.update p j t) i) (Dh (Pi.single j (1 : ℝ)) i) (p j) :=
    projᵢ.hasFDerivAt.comp_hasDerivAt (p j) (hasDerivAt_update_of_hasFDerivAt hh_diff j)
  unfold slutskyMatrixEntry
  rw [hpart, hdh.deriv]
  ring

/-- **Negative semidefiniteness of the Slutsky matrix**:
for every vector `d : Fin n → ℝ`, `∑ i, ∑ j, d i * Sᵢⱼ(p, w) * d j ≤ 0`. -/
theorem slutsky_matrix_neg_semidef {n : ℕ}
    {u : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {u₀ : ℝ}
    {x : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ}
    {p : Fin n → ℝ} {w : ℝ}
    {Dx : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ)}
    {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hh : ∀ q, IsHicksianDemand u X q u₀ (h q))
    (hdual : ∀ᶠ q in nhds p, h q = x q (e q))
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM (x p w)) p)
    (hx_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => x z.1 z.2) Dx (p, w))
    (hh_diff : HasFDerivAt h Dh p)
    (d : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, d i * slutskyMatrixEntry x p w i j * d j ≤ 0 := by
  have hdecomp : d = ∑ j : Fin n, d j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hDh : Dh d = ∑ j : Fin n, d j • Dh (Pi.single j (1 : ℝ)) := by
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul]
  have hquad : ∑ i : Fin n, ∑ j : Fin n, d i * slutskyMatrixEntry x p w i j * d j =
      dot d (Dh d) := by
    simp_rw [slutskyMatrixEntry_eq_hicksian hdual hep he_diff hx_diff hh_diff]
    unfold dot
    rw [hDh]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  exact hicksian_jacobian_neg_semidef hh hh_diff d

/-- **Symmetry of the Slutsky matrix**:
when `e` is `C²` at `p` and `fderiv ℝ e q = dotCLM (h q)` near `p`,
`Sᵢⱼ(p, w) = Sⱼᵢ(p, w)` for all commodities `i, j : Fin n`. -/
theorem slutsky_matrix_symm {n : ℕ}
    {x : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {e : (Fin n → ℝ) → ℝ}
    {p : Fin n → ℝ} {w : ℝ}
    {Dx : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ)}
    {Dh : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (he_c2 : ContDiffAt ℝ 2 e p)
    (he_grad : ∀ᶠ q in nhds p, HasFDerivAt e (dotCLM (h q)) q)
    (hdual : ∀ᶠ q in nhds p, h q = x q (e q))
    (hep : e p = w)
    (he_diff : HasFDerivAt e (dotCLM (x p w)) p)
    (hx_diff : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ => x z.1 z.2) Dx (p, w))
    (hh_diff : HasFDerivAt h Dh p)
    (i j : Fin n) :
    slutskyMatrixEntry x p w i j = slutskyMatrixEntry x p w j i := by
  rw [slutskyMatrixEntry_eq_hicksian hdual hep he_diff hx_diff hh_diff i j,
      slutskyMatrixEntry_eq_hicksian hdual hep he_diff hx_diff hh_diff j i]
  have hsym := hicksian_symmetry_fderiv he_c2 he_grad hh_diff (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  simpa [dot_single_left] using hsym

end ConsumerTheory
