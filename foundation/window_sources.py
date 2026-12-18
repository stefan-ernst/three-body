"""Stage BlockCheck's import closure under disjoint Lean module names.

The pin and the root both have ThreeBody.SpatialNewton and SpatialReadout.
Both also define ThreeBody.spin. Nest local namespaces one level deeper,
keeping the shared Newton equations via Bridge's existing LocalNewton alias.
"""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
out = here / ".lake/window/WindowLocal"
out.mkdir(parents=True, exist_ok=True)
seen = set()


def stage(name):
    if name in seen:
        return
    seen.add(name)
    source = (here.parent / "ThreeBody" / f"{name}.lean").read_text()

    def local(match):
        dep = match[2]
        if not dep:
            return match[1] + "LocalNewton"
        stage(dep)
        return match[1] + "WindowLocal." + dep

    source = re.sub(r"^((?:public )?import )ThreeBody(?:\.(\w+))?\b", local,
                    source, flags=re.MULTILINE)
    source = re.sub(r"^(namespace|end) ThreeBody\b", r"\1 ThreeBody.Local",
                    source, flags=re.MULTILINE)
    # Dot notation on the shared Solves structure looks here.
    source = source.replace("theorem Solves.", "theorem _root_.ThreeBody.Solves.")
    target = out / f"{name}.lean"
    if not target.exists() or target.read_text() != source:
        target.write_text(source)


stage("BlockCheck")
