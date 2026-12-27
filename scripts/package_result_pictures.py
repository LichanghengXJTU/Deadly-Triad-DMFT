"""Build the offline behavior D gallery from the reviewed PNGs, without rendering plots.

Extract the v3.4.0-V0199-V0264 suite_figures tar at the repository root first.
The three summary figures for each configuration are already tracked in Git.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import NamedTemporaryFile
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
NAME = "V0199-V0264-pictures"
SUMMARY = ("all_conditions_atlas", "macro_vs_micro_verification", "contrast_lines_panels")
RESULTS = Path("04_compute_and_curves/results")


def checked_bytes(root, relative, hashes):
    path = root / relative
    if path.is_symlink() or not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"Unsafe input {path}")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != hashes.get(relative.as_posix()):
        raise ValueError(f"Missing or mismatched review digest for {path}")
    return data


def pictures(root, cid):
    audit = root / "00_audit"
    receipt = json.loads((audit / "manual_review.json").read_text(encoding="utf-8"))
    if receipt.get("approved") is not True or receipt["evidence"]["config_id"] != cid:
        raise ValueError(f"Unreviewed configuration {cid}")
    hashes = receipt["evidence"]["files"]
    manifest = checked_bytes(root, Path("00_audit/workflow_run_manifest.json"), hashes)
    spec = json.loads(manifest)["config_spec"]
    if spec["config_id"] != cid or spec["behavior"] != "D":
        raise ValueError(f"Unexpected operator for {cid}")
    files = [RESULTS / f"{cid}_{k}.png" for k in SUMMARY]
    for i in range(1, 8):
        paths = list((root / RESULTS / "suite_figures").glob(f"{cid}_S{i}_*.png"))
        if len(paths) != 1:
            raise ValueError(f"Expected one S{i} figure for {cid}. Extract the matching suite_figures tar.")
        files.append(paths[0].relative_to(root))
    keys = {k for k in hashes if k.startswith(RESULTS.as_posix() + "/") and k.endswith(".png")}
    if keys != {p.as_posix() for p in files}:
        raise ValueError(f"Unexpected picture set for {cid}")
    info = {k: spec[k] for k in ("sampling", "kc", "ka", "has_emphatic_trace")}
    info["files"] = [f"{cid}/{p.name}" for p in files]
    return info, ((p.name, checked_bytes(root, p, hashes)) for p in files)


def package(examples, out):
    index = {}
    sums = []
    template = Path(__file__).with_name("result_pictures.html").read_text(encoding="utf-8")
    out.mkdir(exist_ok=True, parents=True)
    dest = out / (NAME + ".zip")
    with NamedTemporaryFile(dir=out, delete=False) as stream:
        temp = Path(stream.name)
    try:
        with ZipFile(temp, "w") as z:
            def add(key, data):
                item = ZipInfo(NAME + "/" + key)
                item.external_attr = 0o100644 << 16
                z.writestr(item, data)
                sums.append(hashlib.sha256(data).hexdigest() + "  " + key)

            for i in range(199, 265):
                cid = f"V{i:04d}"
                root, = examples.glob(cid + "_*")
                info, files = pictures(root, cid)
                for name, data in files:
                    add(f"{cid}/{name}", data)
                index[cid] = info
            payload = json.dumps(index, separators=(",", ":")).replace("<", r"\u003c")
            add("index.html", template.replace("/*PICTURE_INDEX*/{}", payload).encode())
            add("SHA256SUMS.txt", ("\n".join(sums) + "\n").encode())
        with ZipFile(temp) as z:
            if z.testzip() is not None or len(z.namelist()) != 662:
                raise ValueError("Incomplete ZIP")
        temp.replace(dest)
    finally:
        temp.unlink(missing_ok=True)
    print(f"{dest}  ({len(index)} configurations, {len(sums) - 2} PNGs)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="Destination directory")
    package(ROOT / "examples", parser.parse_args().output)
