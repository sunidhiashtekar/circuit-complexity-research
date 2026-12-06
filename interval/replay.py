"""Replay the manuscript against a built OpenGoat Lean checkout."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import sha1
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen


ENDPOINTS = {
    'V_meta_113027__k11': 'c29ffe02000b310363703003fe86ef3c6613cd64',
    'V_meta_113811__k11': '225cf0beeaffee99b5d829b315ea5ba471a323aa',
}
FAMILY = Path(__file__).resolve().parents[3] / 'pnp-work' / 'family'


def blob_hash(payload):
    return sha1(f'blob {len(payload)}\0'.encode() + payload).hexdigest()


def endpoint(project, module, digest):
    rel = Path('PEqualNP', 'Outside', module + '.lean')
    local = project / rel
    if local.is_file():
        data = local.read_bytes()
        if blob_hash(data) == digest:
            return rel, data
    url = f'https://api.github.com/repos/open-goat/pequalnp-proofs/git/blobs/{digest}'
    with urlopen(Request(url, headers={'Accept': 'application/vnd.github+json'}), timeout=30) as response:
        data = b64decode(json.load(response)['content'])
    if blob_hash(data) != digest:
        raise ValueError(f'endpoint {module} has an unexpected Git object hash')
    return rel, data


def main(args):
    project = args.project.resolve()
    manifest = json.loads((project / 'lake-manifest.json').read_text())
    mathlib = next(item for item in manifest['packages'] if item['name'] == 'mathlib')
    if mathlib['rev'] != 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842':
        raise ValueError('use the Mathlib revision pinned in the artifact README')
    lake = [args.lake, 'env']
    lean = subprocess.check_output([*lake, 'which', 'lean'], cwd=project, text=True).strip()
    lean_path = subprocess.check_output([*lake, 'printenv', 'LEAN_PATH'], cwd=project, text=True).strip()
    version = subprocess.check_output([lean, '--version'], text=True)
    if 'version 4.36.0,' not in version:
        raise ValueError(f'expected Lean 4.36.0, got {version.strip()}')
    paths = [str((project / part).resolve()) for part in lean_path.split(os.pathsep) if part]
    with TemporaryDirectory(prefix='circuit-paper-endpoints-') as directory:
        temp = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, *paths]))
        for module, digest in ENDPOINTS.items():
            rel, data = endpoint(project, module, digest)
            path = temp / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            subprocess.run([lean, '-j1', '-R', temp, '-o', path.with_suffix('.olean'), path],
                           cwd=temp, env=env, check=True)
            print(f'Checked endpoint {module} ({digest})', flush=True)
        env['PATH'] = str(Path(lean).parent) + os.pathsep + env['PATH']
        if args.transfer:
            target = ['--transfer', args.transfer.resolve()]
        else:
            target = ['--headline' if args.headline else '--interval']
        subprocess.run([sys.executable, args.family.resolve() / 'check_modules.py', *target],
                       cwd=temp, env=env, check=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, help='path to the pinned pequalnp-proofs/lean directory')
    parser.add_argument('--family', type=Path, default=FAMILY, help='directory containing the proof modules')
    parser.add_argument('--lake', default='lake')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--transfer', type=Path, help='replay the generated transfer proofs instead')
    mode.add_argument('--headline', action='store_true', help='replay cardinality and the sharp bound separately')
    main(parser.parse_args())
