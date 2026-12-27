# ArithmeticCriticalObstruction

Lean 4 formalization of the 8-dimensional arithmetic critical obstruction for exact critical-rate ($R = 1$) conversion of finite-row quantum experiments: exact residue classification, catalytic cardinality and least-block bounds, dense large-dimension witnesses with no universal dimension cap, degree and branch-count bounds, and topological/analytic obstructions against finite Boolean combinations, Baire-category tests, finite matrix certificates, and finite-precision decision rules.

## Main Declarations (`ArithmeticCriticalObstruction`)

- `ArithmeticCriticalObstruction.rate_one`
- `ArithmeticCriticalObstruction.classification`
- `ArithmeticCriticalObstruction.block_iff_residue`
- `ArithmeticCriticalObstruction.catalytic_least`
- `ArithmeticCriticalObstruction.catalytic_card`
- `ArithmeticCriticalObstruction.rational_instance`
- `ArithmeticCriticalObstruction.large_witnesses_dense`
- `ArithmeticCriticalObstruction.no_dimension_cap`
- `ArithmeticCriticalObstruction.branch_count`
- `ArithmeticCriticalObstruction.degree_bound`
- `ArithmeticCriticalObstruction.finite_boolean_obstruction`
- `ArithmeticCriticalObstruction.baire_obstruction`
- `ArithmeticCriticalObstruction.certificate_obstruction`
- `ArithmeticCriticalObstruction.precision_obstruction`

## Build

```bash
lake exe cache get
lake build
```
