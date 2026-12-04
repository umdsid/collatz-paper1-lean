#!/usr/bin/env python3
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
H=json.loads((p/'FIGURE_SHA256.json').read_text())
assert all(hashlib.sha256((p/f).read_bytes()).hexdigest()==h for f,h in H.items()),'Figure source or frozen data changed'
m=json.loads((p/'figures/manifest.json').read_text());names={f['figure'] for f in m['figures']}
assert len(names)==13 and names=={f.stem for f in (p/'figures').glob('*.pdf')}
assert all((p/'figures'/f['data']).is_file() for f in m['figures'])
print('PASS: 13 frozen figure PDFs, generator and data hashes')
