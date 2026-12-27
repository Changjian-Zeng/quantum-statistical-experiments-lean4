# JointWindowBridge

This package connects the JointWindow modules and the dependencies of QuantumMemoryThresholds with BinaryRatesClean. It provides the memory and orbit modules under the FcbJoint prefix so Lean can resolve them separately from BinaryRatesClean’s QuantumCommon modules. For example, use `import FcbJoint.OrbitUpper`. The declaration names are unchanged.

## Build

```bash
lake exe cache get
lake build
```
