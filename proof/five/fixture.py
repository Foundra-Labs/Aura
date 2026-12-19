"""Reconstruct the two-account ABI from the LiteSVM pre-finalization capture."""
from pathlib import Path
import json


def definition(path: Path):
    row = json.loads(path.read_bytes())
    owner = bytes.fromhex(row['program'])
    buf = bytearray((2).to_bytes(8, 'little'))
    for name, size in [('market', 1184), ('event', 672)]:
        key = bytes.fromhex(row[name])
        data = bytes.fromhex(row[name + 'Data'])
        if len(key) != 32 or len(owner) != 32 or len(data) != size:
            raise ValueError('Wrong account layout')
        buf += bytes([255, 0, int(name == 'market'), 0, 0, 0, 0, 0])
        buf += key + owner + row[name + 'Lamports'].to_bytes(8, 'little')
        buf += size.to_bytes(8, 'little') + data + bytes(10240) + bytes([255]) * 8
    buf += (8).to_bytes(8, 'little') + (3).to_bytes(8, 'little') + owner
    def subtree(items, indent):
        if len(items) == 1:
            i, x = items[0]
            return f'{indent}if off == {i} then 0x{x:016x} else 0'
        mid = len(items) // 2
        return (f'{indent}if off < {items[mid][0]} then\n' +
                subtree(items[:mid], indent + '  ') + f'\n{indent}else\n' +
                subtree(items[mid:], indent + '  '))

    entries = [(i, x) for i in range(0, len(buf), 8)
               if (x := int.from_bytes(buf[i:i+8], 'little'))]
    clauses = subtree(entries, '  ')
    return 'private def value (off : UInt64) : UInt64 :=\n' + clauses + '''

def observed : SvmState := { SvmState.empty with
  slot := ''' + str(row['slot']) + ''', mem := fun ptr =>
    let x := ptr - input
    (value (x &&& 0xfffffffffffffff8) >>> ((x &&& 7) * 8)).toUInt8 }
'''


def roster(path: Path):
    """Extract public IDs from exact byte slices. No normalization of x coordinates."""
    record = json.loads(path.read_bytes())
    journal = bytes.fromhex(record['journalData'])
    event = bytes.fromhex(record['eventData'])
    if len(journal) != 2208 or len(event) != 672:
        raise ValueError('Bad account size')

    def ident(data, offset):
        return '0x' + data[offset:offset+32].hex()

    rows, lookup = [], []
    for i in range(9):
        offset = 48 + 240*i
        wallet = ident(event, 96 + 32*i)
        fields = [wallet] + [ident(journal, offset + x) for x in (0, 40, 80)]
        rows.append('⟨' + ','.join([*fields, str(i//3)]) + '⟩')
        val = int.from_bytes(event[384+i*32:392+i*32], 'little')
        report = [ident(journal, offset + x) for x in (176,208)] + [str(val)]
        lookup.append(f'  if seat.wallet = {wallet} then\n    ⟨' + ','.join(report) + '⟩ else')
    return ('def seats : List Seat :=\n  [' + ',\n   '.join(rows) + ']\n\n' +
            'def reading (seat : Seat) : Report :=\n' + '\n'.join(lookup) + '\n  ⟨0,0,0⟩\n')
