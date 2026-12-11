# ConsumerTheory

[![Lean Action CI](https://github.com/id5463/consumer-theory/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/id5463/consumer-theory/actions/workflows/lean_action_ci.yml)

Formalization of the four pillars of classical microeconomic consumer theory in Lean 4 / Mathlib (`Fin n → ℝ`):

1. **UMP–EMP Duality** (Walras' Law, UMP ⇒ EMP, EMP ⇒ UMP, $e(p, v(p, w)) = w$, $v(p, e(p, u_0)) = u_0$, concavity & homogeneity of the expenditure function).
2. **Shephard's Lemma** ($\nabla_p e(p, u_0) = h(p, u_0)$, compensated law of demand, negative semidefiniteness & symmetry of the Hicksian substitution matrix).
3. **Roy's Identity** ($x_i(p, w) = -\frac{\partial v / \partial p_i}{\partial v / \partial w}$).
4. **The Slutsky Equation** ($\frac{\partial x_i}{\partial p_j} = \frac{\partial h_i}{\partial p_j} - x_j \frac{\partial x_i}{\partial w}$, plus negative semidefiniteness and symmetry of the Slutsky matrix).

**Status:** All theorems proved with zero `sorry`, zero `admit`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems

| Lean Name | File | Statement |
|---|---|---|
| `ConsumerTheory.walras_law` | `ConsumerTheory/Basic.lean` | Local nonsatiation $\implies p \cdot x = w$ |
| `ConsumerTheory.expenditure_homog_one` | `ConsumerTheory/Basic.lean` | $e(tp, u_0) = t\,e(p, u_0)$ for $t > 0$ |
| `ConsumerTheory.expenditure_concave` | `ConsumerTheory/Basic.lean` | $p \mapsto e(p, u_0)$ is concave |
| `ConsumerTheory.hicksian_of_walrasian` | `ConsumerTheory/Duality.lean` | UMP $\implies$ EMP under local nonsatiation |
| `ConsumerTheory.walrasian_of_hicksian` | `ConsumerTheory/Duality.lean` | EMP $\implies$ UMP under convexity, continuity, and cheaper-point condition |
| `ConsumerTheory.expenditure_indirectUtility` | `ConsumerTheory/Duality.lean` | $e(p, v(p, w)) = w$ |
| `ConsumerTheory.indirectUtility_expenditure` | `ConsumerTheory/Duality.lean` | $v(p, e(p, u_0)) = u_0$ |
| `ConsumerTheory.shephard_lemma_fderiv` | `ConsumerTheory/Shephard.lean` | **Shephard's Lemma** (Fréchet derivative form) |
| `ConsumerTheory.shephard_lemma_partial` | `ConsumerTheory/Shephard.lean` | **Shephard's Lemma** ($\partial e / \partial p_i = h_i$) |
| `ConsumerTheory.compensated_law_of_demand` | `ConsumerTheory/Shephard.lean` | $(p - q) \cdot (h(p) - h(q)) \le 0$ |
| `ConsumerTheory.hicksian_jacobian_neg_semidef` | `ConsumerTheory/Shephard.lean` | $d \cdot (Dh\, d) \le 0$ |
| `ConsumerTheory.hicksian_symmetry_fderiv` | `ConsumerTheory/Shephard.lean` | $d_1 \cdot (Dh\, d_2) = d_2 \cdot (Dh\, d_1)$ via Schwarz's theorem |
| `ConsumerTheory.roy_identity_partial` | `ConsumerTheory/Roy.lean` | **Roy's Identity** ($x_i = -(\partial v/\partial p_i)/(\partial v/\partial w)$) |
| `ConsumerTheory.roy_identity_of_expenditure` | `ConsumerTheory/Roy.lean` | End-to-end Roy's Identity from Shephard's Lemma |
| `ConsumerTheory.slutsky_equation_partial` | `ConsumerTheory/Slutsky.lean` | **Slutsky Equation** ($\partial x_i/\partial p_j = \partial h_i/\partial p_j - x_j\,\partial x_i/\partial w$) |
| `ConsumerTheory.slutsky_matrix_neg_semidef` | `ConsumerTheory/Slutsky.lean` | Negative semidefiniteness of the Slutsky matrix |
| `ConsumerTheory.slutsky_matrix_symm` | `ConsumerTheory/Slutsky.lean` | Symmetry of the Slutsky matrix ($S_{ij} = S_{ji}$) |

## Build & Verification

Toolchain: Lean `v4.33.1`, Mathlib `v4.33.1` (pinned in `lake-manifest.json`).

```sh
lake exe cache get
lake build
bash verify.sh
```

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
