# QuantumDivergenceIdentification

Use Lean 4.36.0 and run lake build at the package root. Keep the full
manifest. Extract the two source archives named in dependencies.json into
sibling directories named BinaryRatesClean and DivergenceBarycenter.
Check their SHA-256 digests before extraction. Both projects use the same
Mathlib revision as this package. No changes to their Lean files are needed.

## Entry point

Import QuantumDivergenceIdentification. The theorem complete_identification
has type Complete in the namespace QuantumDivergenceIdentification.
The fields of Complete provide the following results.

* classification and realization give uniqueness and existence of all
  seven finite domains. T means identical rows. S means equal supports.
  L and R are support inclusions in the two directions. J means a nonzero
  intersection, N means nonorthogonality, and O allows all pairs.
  The domain names include their subdomains. The shape of a reference
  picks the smallest domain containing it. A finite value at an orthogonal
  pair forces the full divergence to vanish.
* prepare quantifies over a common channel from a tensor power.
  Rows bundles an arbitrary finite index type and two normalized states.
* identification applies to every reference in the five intermediate
  shapes. FiveDomains includes SectorResult and Identified. SectorLaw
  quantifies over every common channel. The spectrum is the pointwise
  closure of the active readings divided by their reference values.
  Representation is an equivalence with the zero function or a positive
  multiple of a regular Borel probability barycenter.
* parameters supplies a continuous unique extended parameter and identifies
  normalized divergences with the flag law. The zero layer gives closed
  convex hull membership. Both infinite parameters require the two-input
  extremum law. Ordinary logarithmic readings yield spectrum membership
  after division by the reference value. The unit-normalized case gives
  membership of the divergence itself.
* exactComparison and approximateComparison test the same explicit
  spectrum. The latter allows arbitrary targets. Large and Catalytic
  display the block channels and exact return of a finite nonorthogonal
  auxiliary pair. Strict inequalities suffice and weak ones are necessary.
  Perturb varies the first row once before taking copies. conversion gives
  the two rates, the gauge criterion and the weak rate formula.

## Proof map

Families matches each fixed family with its physical ratio set, retaining
only positive denominators, even when the set is empty. The tests use
sources with a reference attached, so no common shape of arbitrary inputs
is assumed. SquareReadings treats the origin separately. Frames and
FrameSum transport the compressed forms through arbitrary choices of bases.
Operators, Evaluation, Samples and TraceForms prove the trace laws.
GeneratorForms proves a positive mass extension with tensor products,
additive direct sums and degree one under common scaling, or the minimum
rule at the origin. Homogeneity also derives the ordinary criterion for
positive additive mass data invariant under repeated identical flags.
TensorMass derives these properties from tensor multiplication, direct
sums and positivity on normalized pairs. Passage extends the binary flag
law to the closure for every probability strictly between zero and one.
HalfFlag proves that one equal mixture identifies the parameter. The derivative,
concentration and integral arguments are in DivergenceBarycenter.
