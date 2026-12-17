"""Package the paper, the Lean sources and the independent review materials."""

from io import BytesIO
import json
from pathlib import Path
import tarfile
import tomllib
import zipfile

ROOT = Path(__file__).resolve().parent
DIST = ROOT / "dist"
METADATA = ("preprint.toml", "lean-toolchain", "lakefile.toml", "lake-manifest.json")


def assemble():
    DIST.mkdir(exist_ok=True)
    files = {name: (ROOT / name).read_bytes() for name in METADATA}
    source = ROOT / "lean"
    files.update({p.relative_to(source).as_posix(): p.read_bytes()
                  for p in sorted(source.rglob("*.lean"))})
    files["lakefile.toml"] = files["lakefile.toml"].replace(b"\r\n", b"\n").replace(
        b'srcDir = "lean"\n', b'')
    config = tomllib.loads(files["preprint.toml"].decode())
    lake = tomllib.loads(files["lakefile.toml"].decode())
    manifest = json.loads(files["lake-manifest.json"])
    assert config["submission"]["problems"] == ["OP-00162"]
    assert config["lean"]["toolchain"] == files["lean-toolchain"].decode().strip() == "leanprover/lean4:v4.35.0"
    assert config["lean"]["entry_modules"] == lake["defaultTargets"] == ["StrictStability"]
    assert "StrictStability.lean" in files and "srcDir" not in lake
    assert manifest["name"] == lake["name"]
    mathlib = next(dep for dep in manifest["packages"] if dep["name"] == "mathlib")
    assert mathlib["inputRev"] == lake["require"][0]["rev"] == "v4.35.0"
    audit = (ROOT / "audit/axioms.txt").read_text(encoding="utf-8")
    for stmt in config["statements"]:
        assert stmt["problem"] == "OP-00162" and stmt["claim"] == "disproof"
        assert f"'{stmt['lean']}' depends on axioms" in audit

    output = DIST / "op00162-lean.tar.gz"
    with tarfile.open(output, "w:gz", format=tarfile.USTAR_FORMAT) as archive:
        for name, data in files.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            archive.addfile(info, BytesIO(data))
    with tarfile.open(output, "r:gz") as archive:
        assert archive.getnames() == list(files)
        assert all(archive.extractfile(name).read() == data for name, data in files.items())
    with zipfile.ZipFile(DIST / "op00162-tex.zip", "w", zipfile.ZIP_DEFLATED) as archive:
        archive.write(ROOT / "paper/main.tex", "main.tex")
    review = [*METADATA, "README.md", "README.zh-CN.md", "CITATION.cff", "package.py",
              "paper/main.tex", "paper/main.pdf", "lean/README.md", "lean/FORMALIZATION.md",
              "audit/README.md", "audit/Audit.lean", "audit/axioms.txt", "audit/replay.txt",
              "audit/archive-build.txt"]
    review.extend("lean/" + name for name in files if name.endswith(".lean"))
    with zipfile.ZipFile(DIST / "op00162-review.zip", "w", zipfile.ZIP_DEFLATED) as archive:
        for name in review:
            archive.write(ROOT / name, name)


if __name__ == "__main__":
    assemble()
