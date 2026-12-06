#!/usr/bin/env python3
"""Reviewer's test 7: malformed and degenerate files through the command line of check16.py.

    python3 rv_malformed.py

Every case is written to out/malformed/NAME.json(.gz), `python3 check16.py FILE [options]` is run on it, and one line is
printed: exit status, what was expected, the first line of interest.  Expectations:
  REJECT   exit status 2 and a line REJECTED
  BOUND    exit status 0 and a line CERTIFIED (the file is of the format, perhaps degenerate)
  (a traceback means that the checker crashed: no bound is certified, but the file was not refused in the documented way)
"""
import gzip
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import rv_tiny                                                                # noqa: E402

OUT = os.path.join(HERE, "out", "malformed")
CHECK = os.path.join(os.path.dirname(HERE), "check16.py")


def base():
    return rv_tiny.two_point_cert([1, 2])


def cases():
    out = []

    def add(name, expect, mod=None, raw=None, args=()):
        o = base()
        if mod:
            r = mod(o)
            if r is not None:
                o = r
        out.append((name, expect, o, raw, list(args)))

    add("valid", "BOUND")
    add("empty-certificate", "BOUND", lambda o: [p.update(shares={}, minor={}) for p in o["pairs"]] and o.update(zonal=[]))
    add("share-key-superscript-two", "REJECT", lambda o: o["pairs"][0]["shares"].update({"²": {"e": 0, "c": [0]}}))
    add("share-key-circled-digit", "REJECT", lambda o: o["pairs"][0]["shares"].update({"①": {"e": 0, "c": [0]}}))
    add("share-key-leading-zero", "REJECT", lambda o: o["pairs"][0]["shares"].update({"01": {"e": 0, "c": [0]}}))
    add("share-key-fullwidth", "REJECT", lambda o: o["pairs"][0]["shares"].update({"１": {"e": 0, "c": [0]}}))
    add("share-for-class-without-third-point", "REJECT", lambda o: o["pairs"][0]["shares"].update({"0": {"e": 0, "c": [0]}}))
    add("N-float", "REJECT?", lambda o: o.update(N=3.0))
    add("class-size-float", "REJECT", lambda o: o.update(class_sizes=[1, 2.0]))
    add("class-size-bool", "REJECT", lambda o: o.update(class_sizes=[True, 2]))
    add("class-size-zero", "REJECT", lambda o: o.update(class_sizes=[1, 2, 0]))
    add("lo-float", "REJECT", lambda o: o["pairs"][0].update(lo=-1.0))
    add("lo-decimal-string", "REJECT", lambda o: o["pairs"][0].update(lo="-1.0"))
    add("lo-with-spaces", "REJECT?", lambda o: o["pairs"][0].update(lo=" -1 "))
    add("lo-with-underscores", "REJECT?", lambda o: o["pairs"][0].update(lo="-1_0/1_0"))
    add("hi-fullwidth-digits", "REJECT?", lambda o: o["pairs"][0].update(hi="９/１０"))
    add("hi-equal-one", "REJECT", lambda o: o["pairs"][0].update(hi="1"))
    add("hi-above-one-with-s0-valid", "REJECT", lambda o: o["pairs"][0].update(hi="3/2"))
    add("lo-equal-hi", "REJECT", lambda o: o["pairs"][0].update(lo=o["pairs"][0]["hi"]))
    add("denominator-zero", "REJECT", lambda o: o["pairs"][0].update(lo="-1/0"))
    add("denominator-negative", "REJECT", lambda o: o["pairs"][0].update(lo="1/-1"))
    add("s0-zero", "REJECT", lambda o: o["pairs"][0].update(s0="0"))
    add("s0-too-large", "REJECT", lambda o: o["pairs"][0].update(s0="1/2"))
    add("s1-too-small", "REJECT", lambda o: o["pairs"][0].update(s1="19/10"))
    add("s0-missing", "REJECT", lambda o: o["pairs"][0].pop("s0"))
    add("pair-missing", "REJECT", lambda o: o["pairs"].pop())
    add("pair-twice", "REJECT", lambda o: o["pairs"].append(o["pairs"][0]))
    add("pair-reversed", "REJECT", lambda o: o["pairs"][0].update(a=1, b=0))
    add("pair-of-a-single-point-class", "REJECT", lambda o: o["pairs"].append(dict(o["pairs"][0], a=0, b=0)))
    add("pair-unknown-key", "REJECT", lambda o: o["pairs"][0].update(tau="0"))
    add("top-unknown-key", "REJECT", lambda o: o.update(cell="x"))
    add("format-other", "REJECT", lambda o: o.update(format="N16-typed-cert-2"))
    add("N-wrong", "REJECT", lambda o: o.update(N=16))
    add("two-points", "REJECT", lambda o: o.update(N=2, class_sizes=[2], pairs=[dict(o["pairs"][1], a=0, b=0, shares={})], zonal=[]))
    add("matrix-entry-float", "REJECT", lambda o: o["zonal"][0]["V"]["m"][0].__setitem__(0, 0.5))
    add("matrix-entry-string", "REJECT", lambda o: o["zonal"][0]["V"]["m"][0].__setitem__(0, "1"))
    add("matrix-entry-bool", "REJECT", lambda o: o["zonal"][0]["V"]["m"][0].__setitem__(0, True))
    add("matrix-ragged", "REJECT", lambda o: o["zonal"][0]["V"]["m"][0].append(1))
    add("matrix-exponent-negative", "REJECT", lambda o: o["zonal"][0]["V"].update(e=-1))
    add("matrix-exponent-huge", "REJECT", lambda o: o["zonal"][0]["V"].update(e=5000))
    add("matrix-extra-key", "REJECT", lambda o: o["zonal"][0]["V"].update(x=1))
    add("zonal-rows-wrong", "REJECT", lambda o: o["zonal"][0]["V"]["m"].append([1]))
    add("zonal-degree-zero", "REJECT", lambda o: o["zonal"][0].update(n=0))
    add("zonal-degree-twice", "REJECT", lambda o: o["zonal"].append(o["zonal"][0]))
    add("zonal-no-columns", "BOUND", lambda o: o["zonal"][0]["V"].update(m=[[], []]))
    add("minor-empty-matrix", "BOUND", lambda o: o["pairs"][0]["minor"].update(lo={"e": 0, "m": []}))
    add("minor-unknown-key", "REJECT", lambda o: o["pairs"][0]["minor"].update(mid={"e": 0, "m": []}))
    add("root-empty", "BOUND", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [], "Y": {"e": 0, "m": []}}))
    add("root-g-no-columns", "BOUND", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [["g"]], "Y": {"e": 0, "m": [[]]}}))
    add("root-g-at-order-1", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 1, "feats": [["g"]], "Y": {"e": 0, "m": [[1]]}}))
    add("root-g-twice", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [["g"], ["g"]], "Y": {"e": 0, "m": [[1], [1]]}}))
    add("root-feature-own-class-single-point", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [[0, 1]], "Y": {"e": 0, "m": [[1]]}}))
    add("root-feature-own-class-two-points", "BOUND", lambda o: o["roots"].append({"a": 1, "k": 0, "feats": [[1, 1]], "Y": {"e": 3, "m": [[1]]}}))
    add("root-order-65", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 65, "feats": [[1, 0]], "Y": {"e": 0, "m": [[1]]}}))
    add("root-feature-degree-65", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [[1, 65]], "Y": {"e": 0, "m": [[1]]}}))
    add("root-feature-bool", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [[1, True]], "Y": {"e": 0, "m": [[1]]}}))
    add("root-rows-wrong", "REJECT", lambda o: o["roots"].append({"a": 0, "k": 0, "feats": [[1, 0]], "Y": {"e": 0, "m": [[1], [1]]}}))
    add("root-twice", "REJECT", lambda o: o["roots"].extend([{"a": 0, "k": 0, "feats": [], "Y": {"e": 0, "m": []}}] * 2))
    add("triple-not-a-type", "REJECT", lambda o: o["triples"].append({"t": [0, 0, 1], "blocks": []}))
    add("triple-unsorted", "REJECT", lambda o: o["triples"].append({"t": [1, 0, 1], "blocks": []}))
    add("triple-unknown-weight", "REJECT", lambda o: o["triples"].append({"t": [0, 1, 1], "blocks": [{"w": "lo3", "deg": 0, "U": {"e": 0, "m": [[1]]}}]}))
    add("triple-weight-list", "REJECT", lambda o: o["triples"].append({"t": [0, 1, 1], "blocks": [{"w": ["one"], "deg": 0, "U": {"e": 0, "m": [[1]]}}]}))
    add("triple-rows-wrong", "REJECT", lambda o: o["triples"].append({"t": [0, 1, 1], "blocks": [{"w": "one", "deg": 1, "U": {"e": 0, "m": [[1]]}}]}))
    add("triple-degree-33", "REJECT", lambda o: o["triples"].append({"t": [0, 1, 1], "blocks": [{"w": "one", "deg": 33, "U": {"e": 0, "m": [[1]]}}]}))
    add("triple-no-columns", "BOUND", lambda o: o["triples"].append({"t": [0, 1, 1], "blocks": [{"w": "det", "deg": 0, "U": {"e": 0, "m": [[]]}}]}))
    add("triple-twice", "REJECT", lambda o: o["triples"].extend([{"t": [0, 1, 1], "blocks": []}] * 2))
    add("extra-not-a-list", "REJECT", lambda o: o["pairs"][0].update(extra="1"))
    add("extra-float", "REJECT", lambda o: o["pairs"][0].update(extra=[0.5]))
    add("extra-zero-polynomial", "BOUND", lambda o: o["pairs"][0].update(extra=["0"]))
    # a certificate that states an added polynomial which the configuration file does not have (finding 1 of REVIEW.md)
    def raise_all(o):
        for p in o["pairs"]:
            for sh in p["shares"].values():
                sh["c"][0] += 1 << sh["e"]               # every share plus 1: K_ab plus (N - 2) = 1
            p["extra"] = ["1"]                           # ... and extra_ab = 1 takes it away again
    out.append(("extra-that-the-cfg-lacks", "REJECT", (lambda o: (raise_all(o), o)[1])(base()), None,
                ["--cfg", os.path.join(OUT, "_cfg-good.json"), "--target", "2"]))
    add("target-malformed", "nonzero", args=["--target", "abc"])
    add("target-not-reached", "status 1", args=["--target", "100"])
    add("cfg-missing-file", "nonzero", args=["--cfg", os.path.join(OUT, "no-such-file.json")])
    # raw texts
    good = json.dumps(base())
    out.append(("raw-empty-file", "REJECT", None, b"", []))
    out.append(("raw-null", "REJECT", None, b"null", []))
    out.append(("raw-list", "REJECT", None, b"[]", []))
    out.append(("raw-trailing-garbage", "REJECT", None, good.encode() + b" x", []))
    out.append(("raw-NaN-entry", "REJECT", None, good.replace('"m": [[', '"m": [[NaN, ', 1).encode(), []))
    out.append(("raw-duplicate-key-N", "REJECT?", None, good.replace('"N": 3', '"N": 16, "N": 3', 1).encode(), []))
    out.append(("raw-duplicate-key-lo", "REJECT?", None, good.replace('"lo": "-1"', '"lo": "-1/2", "lo": "-1"', 1).encode(), []))
    out.append(("raw-deeply-nested-comment", "REJECT", None, (good[:-1] + ', "comment": ' + "[" * 100000 + "]" * 100000 + "}").encode(), []))
    out.append(("raw-utf16", "REJECT?", None, good.encode("utf-16"), []))
    out.append(("raw-gzip-truncated", "REJECT", None, gzip.compress(good.encode())[:-20], []))
    out.append(("raw-gzip-twice", "REJECT", None, gzip.compress(gzip.compress(good.encode())), []))
    gz = bytearray(gzip.compress(good.encode()))
    for i in range(40, 60):
        gz[i] ^= 0xFF                                    # damage inside the compressed stream
    out.append(("raw-gzip-damaged-stream", "REJECT", None, bytes(gz), []))
    gz = bytearray(gzip.compress(good.encode()))
    gz[-6] ^= 0x01                                       # damage in the checksum at the end
    out.append(("raw-gzip-wrong-checksum", "REJECT", None, bytes(gz), []))
    out.append(("raw-invalid-utf8", "REJECT", None, good.encode().replace(b"rv-tiny", b"rv-\xff\xfe"), []))
    out.append(("raw-gzip-two-members", "REJECT?", None, gzip.compress(good.encode()[:100]) + gzip.compress(good.encode()[100:]), []))
    sys.set_int_max_str_digits(0)
    o = base()
    o["pairs"][0]["minor"]["lo"]["m"][0][0] = 10 ** 6000
    out.append(("raw-huge-integer", "BOUND", None, json.dumps(o).encode(), []))
    return out


def main():
    os.makedirs(OUT, exist_ok=True)
    cfg = {"class_sizes": [1, 2], "pair_bounds": {"0,1": ["-1", "9/10"], "1,1": ["-1", "9/10"]}}
    json.dump(cfg, open(os.path.join(OUT, "_cfg-good.json"), "w"))
    json.dump(dict(cfg, pair_bounds={"0,1": [-1, 0.9], "1,1": [-1, 0.9]}), open(os.path.join(OUT, "_cfg-floats.json"), "w"))
    json.dump(dict(cfg, pair_bounds={"0,1": ["-1", "9/10"], "1,1": ["-1", "4/5"]}), open(os.path.join(OUT, "_cfg-other-interval.json"), "w"))
    json.dump(dict(cfg, pair_extra={"0,1": [-0.01, 0.0, -0.01]}), open(os.path.join(OUT, "_cfg-with-extra.json"), "w"))
    lst = cases()
    for nm, cf, ex in (("cfg-good", "_cfg-good.json", "BOUND"), ("cfg-floats", "_cfg-floats.json", "REJECT"), ("cfg-other-interval", "_cfg-other-interval.json", "REJECT"),
                       ("cfg-with-extra-that-the-certificate-lacks", "_cfg-with-extra.json", "REJECT")):
        lst.append((nm, ex, base(), None, ["--cfg", os.path.join(OUT, cf)]))
    surprises = 0
    for name, expect, obj, raw, args in lst:
        path = os.path.join(OUT, name + ".json")
        if raw is None:
            raw = json.dumps(obj).encode()
        open(path, "wb").write(raw)
        r = subprocess.run([sys.executable, "-B", CHECK, path] + args, capture_output=True, text=True)
        text = r.stdout + r.stderr
        lines = [ln for ln in text.splitlines() if ln.startswith(("REJECTED", "CERTIFIED")) or "Error" in ln or "target" in ln or "added pol" in ln or "cell compared" in ln]
        tb = "Traceback" in text
        got = "CRASH (traceback)" if tb else ("REJECT" if r.returncode == 2 and "REJECTED" in text else ("BOUND" if "CERTIFIED" in text else "?"))
        certified_before_crash = tb and "CERTIFIED" in text
        ok = (expect.rstrip("?") == got) or (expect == "nonzero" and r.returncode != 0) or (expect == "status 1" and r.returncode == 1)
        note = ""
        if not ok:
            surprises += 1
            note = "   <-- not as expected"
        if expect.endswith("?"):
            note += "   (accepting this is harmless for the bound; see REVIEW.md)" if got == "BOUND" else ""
        print(f"{name}: exit {r.returncode}, {got}{' after printing CERTIFIED' if certified_before_crash else ''}; expected {expect}{note}\n      "
              + " | ".join(ln.strip()[:150] for ln in lines[-3:]))
    print(f"{len(lst)} cases, {surprises} not as expected")


if __name__ == "__main__":
    main()
