#!/usr/bin/env bash
# Run only on a fresh GitHub-hosted Ubuntu 24.04 x64 runner.
set -euo pipefail
export LC_ALL=C
test "$RUNNER_OS" = Linux
test "$RUNNER_ARCH" = X64
test "$(uname -m)" = x86_64
test "$(dpkg --print-architecture)" = amd64
test "$(id -u)" -ne 0
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
uname -srm
lscpu | grep -E 'Architecture|Model name|Hypervisor vendor'
for flag in popcnt bmi1 bmi2; do
  grep -qw "$flag" /proc/cpuinfo || { echo "Missing CPU flag $flag" >&2; exit 1; }
done
echo 'Native x86-64 with popcnt, bmi1, bmi2'

# The sandbox comes from Ubuntu's authenticated system packages.
if ! command -v bwrap >/dev/null; then
  sudo -n apt-get -q update
  sudo -n apt-get install -y --no-install-recommends bubblewrap
fi
bwrap --version

# Create a fresh lab. All checker downloads and compilation run unprivileged.
sudo -n mkdir /lab
sudo -n chown "$(id -u):$(id -g)" /lab
mkdir -p /lab/{compiled,challenge,stage,task/con-agua}
python3 -I -B - <<'PY'
import hashlib
import json
from pathlib import Path
import re
import subprocess

sources = json.loads(Path('.github/lean/sources.json').read_text())
binaries = {'doppio', 'soulgem'}
if set(sources) != binaries | {'main.c', 'checker.s', 'pins.bin', 'reasons.h'}:
    raise SystemExit('Unexpected checker manifest')
for name, (digest, url) in sources.items():
    if not re.fullmatch(r'[0-9a-f]{64}', digest) or not re.fullmatch(
        r'https://raw\.githubusercontent\.com/(?:leanprover/con-agua|leanprover/doppio|gonercat/soulgem)/'
        r'[0-9a-f]{40}/(?:checker/)?(?:bin/)?' + re.escape(name), url
    ):
        raise SystemExit(f'Invalid source pin for {name}')
    dest = Path('/lab/task') if name in binaries else Path('/lab/task/con-agua')
    path = dest / name
    subprocess.run(['curl', '-qfsSL', '--proto', '=https', '--retry', '4',
                    '-o', path, url], check=True)
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f'Hash mismatch for {name}')
    print(name, digest)
PY
cd /lab/task
chmod 0555 doppio soulgem

# Compile the pinned C harness and assembly without network access or root.
cd con-agua
image=gcc@sha256:3a120d6c620cdd4d7d7a1e431383f78b33ceba3750b181343309219504f12bab
docker pull --platform=linux/amd64 "$image"
docker run --rm --platform=linux/amd64 --network=none --cap-drop=ALL \
  --security-opt=no-new-privileges --user "$(id -u):$(id -g)" \
  --volume "$PWD:/src" --workdir /src "$image" \
  gcc -std=gnu23 -O2 -pthread -static -o checker main.c checker.s

cd /lab/task
for file in con-agua/checker doppio soulgem; do
  file "$file"
  readelf -h "$file" | grep -i 'Machine:.*X86-64'
  sha256sum "$file"
done

cd /lab
curl -qfsSL --proto '=https' --retry 4 -o lean.tar.zst \
  https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst
echo '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  lean.tar.zst' | sha256sum --check
tar --zstd -xf lean.tar.zst
rm lean.tar.zst
mv lean-4.36.0-linux lean
echo "/lab/lean/bin" >> "$GITHUB_PATH"
