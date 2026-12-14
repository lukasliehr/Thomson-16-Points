"""Small adversarial tests of replay failure paths using the stored proofs.
All mutations stay in memory or a temporary directory.
"""

from pathlib import Path
from collections import Counter
import gzip, io, tempfile
from branches import DEPTH, FULL, MAGIC, RANKS, slots_for, verify_node, replay
from certify import Proof, kernel, here, load, U
from audit import independent


def expect_failure(title, call):
    try:
        call()
    except (AssertionError, IndexError, ValueError):
        print("Rejected", title)
        return
    raise RuntimeError(f"Unexpected acceptance of {title}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    with tempfile.TemporaryDirectory() as td:
        proof = Proof(kernel(td), 5, DEPTH, True)
        path = here / "g004.gz"
        with gzip.open(path, "rb") as f:
            assert f.readline() == MAGIC
            name = f.readline()
            key = name.decode().strip()
            slots = slots_for(proof, key)
            cuts = bytearray(FULL)
            first = f.read(2)
            tag = first[0]
            assert tag < 120 and 0 < first[1] < 32
            cuts[2 * tag + 1] = first[1]
            while (x := f.read(1)[0]) != 120:
                m = f.read(1)[0]
                assert cuts[2 * x] < m < cuts[2 * x + 1]
                cuts[2 * x + 1] = m
            buf = f.read(32 * sum(RANKS))
        cuts = bytes(cuts)
        assert independent(proof, slots, RANKS, buf, cuts) == proof.evaluate(slots, RANKS, buf, cuts) > U
        print("Matched first deep leaf by Python integers")

        def check(data):
            verify_node(io.BytesIO(data), proof, slots, cuts, 0, Counter(bound=100))

        check(b"x" + buf)
        expect_failure("missing final byte", lambda: check(b"x" + buf[:-1]))
        expect_failure("all harmonic factors zero", lambda: check(b"x" + bytes(len(buf))))
        expect_failure("empty left child", lambda: check(bytes([0, cuts[0]])))
        expect_failure("pair number out of range", lambda: check(bytes([121, 2])))
        # Replace the root with a subdivision lacking any child record.
        broken = Path(td) / "broken.gz"
        broken.write_bytes(gzip.compress(MAGIC + name + first))
        expect_failure("tree with omitted children", lambda: replay(proof, broken, {key}))
        expect_failure("an unassigned graph identifier", lambda: replay(proof, broken, set()))
        k, d, h, ranks, good = next(load(here / "fast.gz"))
        one = Proof(proof.fn, d, h)
        assert one.bound(k, ranks, good) > U
        assert one.bound(k, ranks, bytes(len(good))) <= U
        print("PASS  rejection tests")


if __name__ == "__main__":
    main()
