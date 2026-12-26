# DivergenceBarycenter

Run lake build with the selected Lean toolchain. Mathlib is the only direct
dependency. The manifest pins its dependency graph.

## Statements

* Model defines the exact block rate as a supremum. The test formula is only
  needed for sources padded with a reference. Generator additivity, positivity
  on that reference and the formula imply monotonicity.
* Compact and Representation prove compactness in the product topology,
  preservation of the laws, and the regular Borel probability representation.
  Separation uses the closure of rational multiples of centered differences.
  The strict positive cone is open by compactness. RealRMK supplies the measure.
* Flag, Exchange and Variance prove the local derivative bounds, integral
  identities through order three, and concentration for finite parameters.
* Endpoints uses joint flags of two powers. Pointwise uses compactness for
  simultaneous equality and finite projections for the closed convex hull.
* Identification assumes a continuous extended parameter on the closed
  spectrum. Only probabilities between one quarter and three quarters are
  used. At either infinite parameter the binary extremum law is required.
* Ordinary gives the logarithmic specialization and the converse for
  nonnegative multiples of probability barycenters.

The main results are Tests.represent, Tests.converse, identify_measure,
Tests.identify and Tests.ordinary in namespace DivergenceBarycenter.
All membership statements use normalization at the reference.
