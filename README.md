# AWS LC Proofs with ISAKit

This repository is a demonstration of using ISAKit to prove correctness
properties about real software. We have a collection of Lean proofs for various
routines from [AWS libcrypto](https://github.com/aws/aws-lc) that use AArch64
and x86-64 semantics in Lean compiled from the official Arm and Intel
specifications. Please see each case for details.

- [gcm_gmult_v8](AwsLcProofs/GcmGmultV8/README.md) (AArch64)
- [gcm_init_v8](AwsLcProofs/GcmInitV8/README.md) (AArch64)
- [gcm_ghash_v8](AwsLcProofs/GcmGhashV8/README.md) (AArch64)
- [gcm_gmult_clmul](AwsLcProofs/GcmGmultClmul/README.md) (x86-64)
- [gcm_init_clmul](AwsLcProofs/GcmInitClmul/README.md) (x86-64)
