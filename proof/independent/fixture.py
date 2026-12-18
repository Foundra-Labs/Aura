"""Encode one observed LiteSVM market as a Lean input for the finalization instruction."""
import json
from pathlib import Path


def definition(path: Path):
    rec = json.loads(path.read_bytes())
    data, key, program = (bytes.fromhex(rec[k]) for k in ("data", "market", "owner"))
    if len(data) != 952 or len(key) != 32 or len(program) != 32:
        raise ValueError("Unexpected V5 record shape")
    buf = bytearray(11344)
    buf[0] = 1
    buf[8] = 255
    buf[10] = 1
    buf[16:48] = key
    buf[48:80] = program
    buf[80:88] = rec["lamports"].to_bytes(8, "little")
    buf[88:96] = len(data).to_bytes(8, "little")
    buf[96:1048] = data
    buf[11288:11296] = bytes([255]) * 8
    buf[11296] = 8
    buf[11304] = 3
    buf[11312:] = program
    words = [(i, int.from_bytes(buf[i:i+8], "little")) for i in range(0, len(buf), 8)]
    clauses = "".join(f"  if offset == {i} then 0x{v:016x} else\n" for i, v in words if v)
    return """private def word (offset : UInt64) : UInt64 :=
""" + clauses + """  0

def observed : SvmState := { SvmState.empty with
  slot := """ + str(rec["slot"]) + """, mem := fun ptr =>
    let x := ptr - Seal.input
    (word (x &&& 0xfffffffffffffff8) >>> ((x &&& 7) * 8)).toUInt8 }
"""
