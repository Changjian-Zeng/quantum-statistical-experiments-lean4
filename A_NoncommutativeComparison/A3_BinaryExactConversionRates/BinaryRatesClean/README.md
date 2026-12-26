# BinaryRatesClean

This Lean 4 library formalizes conversion rates for binary quantum statistical
experiments. It treats exact conversions, comparison with auxiliary systems,
and weak comparison. The entry theorems keep the state hypotheses and the
quantifiers over block lengths, rates, and channels in their Lean statements.

## Build

Install Git and [Elan](https://github.com/leanprover/elan). Extract the source
archive into an empty directory. From the directory containing `lakefile.toml`,
run

```sh
lake build
```

The first build needs network access to fetch the toolchain and dependencies.
The project selects Lean 4.36.0 and pins its only direct dependency,
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Lake resolves Mathlib's dependencies and creates its local manifest.
All project sources are included. The default target also builds the examples
and the axiom checks.

## Entry points

A downstream file can start with

```lean
import BinaryRatesClean

#check @PinnedRates.binary_physical
#check @NestTensor.rates
#print axioms NestTensor.fixed_face
```

| File | Theorems | What to inspect |
| --- | --- | --- |
| [BinaryOptimum](BinaryOptimum.lean) | `PinnedRates.binary_optimum`, `PinnedRates.binary_physical`, `PinnedRates.binary_rate` | The optimum, the channel formulation with a strict rate cutoff, and the formula with charts in both row orders |
| [PinTableOptimum](PinTableOptimum.lean) | `PinnedRates.table_optimal`, `PinnedRates.table_physical` | The table formulation and its block conversion criterion |
| [NestRateEntry](NestRateEntry.lean) | `NestTensor.rates`, `NestTensor.physical_table`, `NestTensor.fixed_face` | Rate formulas, weak comparison, and the specialization assuming inclusion of the target ranges |
| [NestRateSingle](NestRateSingle.lean) | `NestTensor.weak_table` | The weak comparison criterion for a strictly positive real rate |

[ReleaseAudit.lean](ReleaseAudit.lean) displays the types and axiom
dependencies of all nine declarations. After building, replay these checks with

```sh
lake env lean ReleaseAudit.lean
```

