#!/bin/bash
# Regenerates the program and the model of a function of AWS-LC. The function
# is assembled from the generated AArch64 assembly of an AWS-LC checkout, its
# instructions are extracted into a configuration, a Lean program, and the
# lemmas that fetch and dispatch each instruction, and isakit specializes the
# AArch64 specification to those instructions.
#
# Usage: tools/gen.sh ASM SYMBOL MODULE
#
# ASM is a path relative to generated-src/linux-aarch64 of the checkout.
#
# Environment:
#   AWS_LC_DIR  checkout of AWS-LC, external/aws-lc by default, which
#               tools/fetch-aws-lc.sh creates
#   ISAKIT      isakit driver, ../isakit/build/isakit/bin/isakit by default

set -euo pipefail

if [ $# -ne 3 ]; then
    echo "usage: $0 ASM SYMBOL MODULE" >&2
    exit 1
fi
asm=$1
symbol=$2
module=$3

root=$(cd "$(dirname "$0")/.." && pwd)
aws_lc=${AWS_LC_DIR:-$root/external/aws-lc}
isakit=${ISAKIT:-$root/../isakit/build/isakit/bin/isakit}
if [ ! -d "$aws_lc" ]; then
    echo "error: $aws_lc does not exist, run tools/fetch-aws-lc.sh" >&2
    exit 1
fi
commit=$(git -C "$aws_lc" rev-parse --short=12 HEAD)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
clang --target=aarch64-linux-gnu -c -I "$aws_lc/include" \
    "$aws_lc/generated-src/linux-aarch64/$asm" -o "$work/obj.o"
python3 -I "$root/tools/extract.py" "$work/obj.o" "$symbol" "$module" \
    "AWS-LC $commit $asm"
"$isakit" --target=aarch64 --config="$root/configs/$symbol.yaml" \
    --namespace="AwsLc.$module.Model" --lean-tests=10 \
    -o "$root/AwsLcProofs/$module/Model.lean"
