#!/bin/sh
# The one run of a batch of this test. From a checkout of Adynatos inside this repository,
# at the commit the batch's protocol pins and with its toolchain:
#
#     cd adynatos
#     sh ../heldout/size35-length12/run.sh b ../heldout/size35-length12/b/run
#
# It runs the five commands of the protocol. The checks come first. The search with its
# verification, the controls and the open equation then run side by side. OUT must not
# exist. OUT/logs holds the output of each command, and run.log the commits and the times.
set -u
batch=$1
out=$2
here=../heldout/size35-length12
head="adynatos $(git rev-parse HEAD), $(git status --porcelain | wc -l | tr -d ' ') changes"
head="$head; research $(git -C $here rev-parse HEAD), $(git -C $here status --porcelain | wc -l | tr -d ' ') changes"
mkdir "$out" "$out/logs" || exit 1
log=$out/logs/run.log
echo "$head" > "$log"

load() {
    sysctl -n vm.loadavg 2>/dev/null || cut -d' ' -f1-3 /proc/loadavg
}

step() {
    name=$1
    shift
    start=$(date +%s)
    echo "== $name: start $(date -u +%Y-%m-%dT%H:%M:%SZ), load $(load)" >> "$log"
    "$@" > "$out/logs/$name.log" 2>&1
    code=$?
    echo "== $name: exit $code after $(($(date +%s) - start)) s" >> "$log"
    return $code
}

step checks lake env python3 -BS $here/check.py . "$batch" "$out/checks" || exit 1
{
    step proofs lake env python3 -BS manifest.py manifest $here/"$batch"/cases.json --batch --out "$out/proofs" &&
    step verify lake env python3 -BS manifest.py verify $here/"$batch"/cases.json --batch --out "$out/proofs"
} &
step controls lake env python3 -BS manifest.py manifest "$out/checks/controls.json" --batch --out "$out/controls" &
step open lake env python3 -BS manifest.py manifest $here/open.json --batch --out "$out/open" &
wait
echo "== done $(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$log"
! grep -q 'exit [1-9]' "$log"
