#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

SOURCES="ConsumerTheory.lean ConsumerTheory/*.lean"
REQUIRED=(
  "ConsumerTheory.walras_law"
  "ConsumerTheory.expenditure_homog_one"
  "ConsumerTheory.expenditure_concave"
  "ConsumerTheory.hicksian_of_walrasian"
  "ConsumerTheory.walrasian_of_hicksian"
  "ConsumerTheory.expenditure_indirectUtility"
  "ConsumerTheory.indirectUtility_expenditure"
  "ConsumerTheory.shephard_lemma_fderiv"
  "ConsumerTheory.shephard_lemma_partial"
  "ConsumerTheory.compensated_law_of_demand"
  "ConsumerTheory.hicksian_jacobian_neg_semidef"
  "ConsumerTheory.hicksian_symmetry_fderiv"
  "ConsumerTheory.roy_identity_partial"
  "ConsumerTheory.roy_identity_of_expenditure"
  "ConsumerTheory.slutsky_equation_partial"
  "ConsumerTheory.slutsky_matrix_neg_semidef"
  "ConsumerTheory.slutsky_matrix_symm"
)

if grep -rnE '\b(sorry|admit|axiom)\b' $SOURCES; then
  echo "FAIL: found forbidden token (sorry/admit/axiom)"
  exit 1
fi

lake build ConsumerTheory

chk=".verify_axioms_$$.lean"
trap 'rm -f "$chk"' EXIT
{
  echo "import ConsumerTheory"
  for t in "${REQUIRED[@]}"; do
    echo "#print axioms $t"
  done
} > "$chk"

out=$(lake env lean "$chk" 2>&1)
printf '%s\n' "$out"

bad=$(printf '%s\n' "$out" \
  | grep "depends on axioms" \
  | sed 's/.*depends on axioms: *\[//; s/\].*//' \
  | tr ',' '\n' \
  | sed 's/^ *//; s/ *$//' \
  | grep -v '^$' \
  | sort -u \
  | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)

if [ -n "$bad" ]; then
  echo "FAIL: nonstandard axioms detected: $bad"
  exit 1
fi

echo "PASS (${#REQUIRED[@]} main theorems verified, standard axioms only)"
