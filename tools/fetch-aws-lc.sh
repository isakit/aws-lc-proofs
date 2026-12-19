#!/bin/bash
# Checks out the revision of AWS-LC that the proofs are about into
# external/aws-lc, with only the generated AArch64 and x86-64 assembly and the
# headers it includes.
#
# Usage: tools/fetch-aws-lc.sh

set -euo pipefail

revision=d4138ba56e985b8795789808f4cc12aa3e52ad35
root=$(cd "$(dirname "$0")/.." && pwd)
dir=$root/external/aws-lc

if [ ! -d "$dir/.git" ]; then
    git clone --filter=blob:none --no-checkout --sparse \
        https://github.com/aws/aws-lc "$dir"
fi
git -C "$dir" sparse-checkout set generated-src/linux-aarch64 \
    generated-src/linux-x86_64 include
git -C "$dir" fetch --filter=blob:none origin "$revision"
git -C "$dir" checkout --quiet "$revision"
